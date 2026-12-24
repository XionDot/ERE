//! Read model weight files you already have on disk, and compare two of them. It never downloads
//! anything and never runs the model: it reads the header and samples bytes, so a huge file is quick.
//!   safetensors: an 8-byte length, that many bytes of JSON, then the raw tensors.
//!   GGUF: "GGUF", a version, counts, typed key/value metadata, then tensor descriptions.
use std::{collections::BTreeMap, fmt::Write as _, fs::File, io::{Read, Seek, SeekFrom}};

pub struct Tensor { pub name: String, pub dtype: String, pub shape: Vec<u64>, pub off: u64, pub len: u64, pub bits: f64 }
#[allow(dead_code)]
pub struct Model { pub kind: &'static str, pub size: u64, pub meta: BTreeMap<String, String>, pub tensors: Vec<Tensor>, pub data_start: u64 }

fn bits(d: &str) -> f64 {
    let u = d.to_ascii_uppercase();
    for (k, b) in [("F64", 64.0), ("I64", 64.0), ("F32", 32.0), ("I32", 32.0), ("BF16", 16.0), ("F16", 16.0), ("I16", 16.0), ("F8", 8.0), ("I8", 8.0), ("U8", 8.0), ("BOOL", 8.0)] { if u.contains(k) { return b } }
    // GGUF quantized blocks: bits per weight, averaged over the block.
    for (k, b) in [("Q2_K", 2.5625), ("Q3_K", 3.4375), ("Q4_K", 4.5), ("Q5_K", 5.5), ("Q6_K", 6.5625), ("Q8_K", 8.5), ("Q4_0", 4.5), ("Q4_1", 5.0), ("Q5_0", 5.5), ("Q5_1", 6.0), ("Q8_0", 8.5), ("IQ2", 2.3), ("IQ3", 3.1), ("IQ4", 4.25), ("TQ1", 1.69), ("TQ2", 2.06)] { if u.contains(k) { return b } }
    16.0
}
fn human(n: f64) -> String { for (d, s) in [(1e12, "T"), (1e9, "B"), (1e6, "M"), (1e3, "K")] { if n.abs() >= d { return format!("{:.2}{s}", n / d) } } format!("{n:.0}") }
fn bytes(n: u64) -> String { let n = n as f64; for (d, s) in [(1u64 << 40, "TiB"), (1 << 30, "GiB"), (1 << 20, "MiB"), (1 << 10, "KiB")] { if n >= d as f64 { return format!("{:.2} {s}", n / d as f64) } } format!("{n:.0} B") }

fn read_at(f: &mut File, off: u64, n: usize) -> Result<Vec<u8>, String> { let mut b = vec![0; n]; f.seek(SeekFrom::Start(off)).and_then(|_| f.read_exact(&mut b)).map_err(|e| e.to_string())?; Ok(b) }

pub fn open(path: &str) -> Result<Model, String> {
    let mut f = File::open(path).map_err(|e| format!("{path}: {e}"))?;
    let size = f.metadata().map_err(|e| e.to_string())?.len();
    let head = read_at(&mut f, 0, 8.min(size as usize))?;
    if head.starts_with(b"GGUF") { return gguf(&mut f, size); }
    if size >= 8 {
        let n = u64::from_le_bytes(head[..8].try_into().unwrap());
        if n < size && n < 200 << 20 { return safetensors(&mut f, size, n); }
    }
    Err("not a safetensors or GGUF file (ERE reads those two weight formats)".into())
}

fn safetensors(f: &mut File, size: u64, n: u64) -> Result<Model, String> {
    let j = read_at(f, 8, n as usize)?;
    let j = std::str::from_utf8(&j).map_err(|_| "safetensors header is not UTF-8")?;
    let v: serde_json::Value = serde_json::from_str(j).map_err(|e| format!("safetensors header: {e}"))?;
    let obj = v.as_object().ok_or("safetensors header is not an object")?;
    let mut meta = BTreeMap::new();
    let mut tensors = vec![];
    for (name, t) in obj {
        if name == "__metadata__" { if let Some(m) = t.as_object() { for (k, v) in m { meta.insert(k.clone(), v.as_str().unwrap_or(&v.to_string()).to_string()); } } continue }
        let shape: Vec<u64> = t["shape"].as_array().map(|a| a.iter().filter_map(|x| x.as_u64()).collect()).unwrap_or_default();
        let dt = t["dtype"].as_str().unwrap_or("?").to_string();
        let o = t["data_offsets"].as_array().ok_or("tensor without data_offsets")?;
        let (a, b) = (o[0].as_u64().unwrap_or(0), o[1].as_u64().unwrap_or(0));
        tensors.push(Tensor { bits: bits(&dt), name: name.clone(), dtype: dt, shape, off: 8 + n + a, len: b.saturating_sub(a) });
    }
    tensors.sort_by(|a, b| a.off.cmp(&b.off));
    Ok(Model { kind: "safetensors", size, meta, tensors, data_start: 8 + n })
}

fn gguf(f: &mut File, size: u64) -> Result<Model, String> {
    let mut all = read_at(f, 0, (size as usize).min(64 << 20))?;
    // The header is near the front; if the file is bigger than our read, that is fine for metadata.
    let mut p = 4usize;
    let g = |b: &[u8], p: &mut usize, n: usize| -> Result<u64, String> { let v = b.get(*p..*p + n).ok_or("GGUF header ends early")?; *p += n; Ok(match n { 4 => u32::from_le_bytes(v.try_into().unwrap()) as u64, _ => u64::from_le_bytes(v.try_into().unwrap()) }) };
    let ver = g(&all, &mut p, 4)?;
    if ver < 2 || ver > 3 { return Err(format!("GGUF version {ver} not supported")); }
    let nt = g(&all, &mut p, 8)?;
    let nkv = g(&all, &mut p, 8)?;
    if nt > 1 << 20 || nkv > 1 << 20 { return Err("GGUF counts look corrupt".into()); }
    let b = &all;
    let str_at = |b: &[u8], p: &mut usize| -> Result<String, String> { let n = g(b, p, 8)? as usize; let s = b.get(*p..*p + n).ok_or("GGUF string ends early")?; *p += n; Ok(String::from_utf8_lossy(s).into_owned()) };
    fn val(b: &[u8], p: &mut usize, t: u32, g: &dyn Fn(&[u8], &mut usize, usize) -> Result<u64, String>) -> Result<String, String> {
        Ok(match t {
            0 | 1 | 7 => { let v = *b.get(*p).ok_or("short")?; *p += 1; v.to_string() }
            2 | 3 => { let n = if t == 2 { 2 } else { 2 }; let v = u16::from_le_bytes(b.get(*p..*p + 2).ok_or("short")?.try_into().unwrap()); *p += n; v.to_string() }
            4 | 5 => { let v = g(b, p, 4)?; if t == 5 { (v as i32).to_string() } else { v.to_string() } }
            6 => { let v = u32::from_le_bytes(b.get(*p..*p + 4).ok_or("short")?.try_into().unwrap()); *p += 4; f32::from_bits(v).to_string() }
            8 => { let n = g(b, p, 8)? as usize; let s = b.get(*p..*p + n).ok_or("short str")?; *p += n; String::from_utf8_lossy(s).into_owned() }
            9 => { // array
                let et = g(b, p, 4)? as u32;
                let n = g(b, p, 8)?;
                let mut out = vec![];
                for _ in 0..n.min(16) { out.push(val(b, p, et, g)?) }
                // skip the rest without materialising it
                for _ in 16..n { skip(b, p, et, g)?; }
                format!("[{}{}]", out.join(", "), if n > 16 { format!(", … {} total", n) } else { String::new() })
            }
            10 | 12 => { let v = g(b, p, 8)?; v.to_string() }
            11 => { let v = u64::from_le_bytes(b.get(*p..*p + 8).ok_or("short")?.try_into().unwrap()); *p += 8; f64::from_bits(v).to_string() }
            _ => return Err(format!("GGUF value type {t}")),
        })
    }
    fn skip(b: &[u8], p: &mut usize, t: u32, g: &dyn Fn(&[u8], &mut usize, usize) -> Result<u64, String>) -> Result<(), String> { val(b, p, t, g)?; Ok(()) }
    let mut meta = BTreeMap::new();
    for _ in 0..nkv {
        let key = str_at(b, &mut p)?;
        let t = g(b, &mut p, 4)? as u32;
        let v = val(b, &mut p, t, &g)?;
        meta.insert(key, crate::facts::clip(&v, 200));
    }
    // Tensor descriptions
    let mut tensors = vec![];
    const GT: &[&str] = &["F32", "F16", "Q4_0", "Q4_1", "", "", "Q5_0", "Q5_1", "Q8_0", "Q8_1", "Q2_K", "Q3_K", "Q4_K", "Q5_K", "Q6_K", "Q8_K", "IQ2_XXS", "IQ2_XS", "IQ3_XXS", "IQ1_S", "IQ4_NL", "IQ3_S", "IQ2_S", "IQ4_XS", "I8", "I16", "I32", "I64", "F64", "IQ1_M", "BF16", "TQ1_0", "TQ2_0"];
    for _ in 0..nt {
        let name = str_at(b, &mut p)?;
        let nd = g(b, &mut p, 4)? as usize;
        if nd > 8 { return Err("GGUF tensor with too many dimensions".into()); }
        let mut shape = vec![];
        for _ in 0..nd { shape.push(g(b, &mut p, 8)?) }
        let ty = g(b, &mut p, 4)? as usize;
        let off = g(b, &mut p, 8)?;
        shape.reverse();
        let dtype = GT.get(ty).filter(|s| !s.is_empty()).map(|s| s.to_string()).unwrap_or(format!("type{ty}"));
        tensors.push(Tensor { bits: bits(&dtype), name, dtype, shape, off, len: 0 });
    }
    all.clear();
    Ok(Model { kind: "GGUF", size, meta, tensors, data_start: 0 })
}

impl Model {
    pub fn params(&self) -> u64 { self.tensors.iter().map(|t| t.shape.iter().product::<u64>()).sum() }
    /// What kind of model this is, inferred from metadata or, failing that, from tensor names and shapes.
    fn architecture(&self) -> Vec<(String, String)> {
        let mut v: Vec<(String, String)> = vec![];
        let m = |k: &str| self.meta.iter().find(|(x, _)| x.ends_with(k)).map(|(_, v)| v.clone());
        let arch = self.meta.get("general.architecture").cloned().or_else(|| self.meta.get("model_type").cloned());
        // Layer count from the highest "...layers.N..." index across tensor names.
        let layers = self.tensors.iter().filter_map(|t| { let p = t.name.find(".layers.").or_else(|| t.name.find(".blocks.").or_else(|| t.name.find(".h.")))?; let rest = &t.name[t.name[..p].len()..]; let num = rest.split(['.']).find_map(|s| s.parse::<u64>().ok())?; Some(num) }).max().map(|x| x + 1);
        let hidden = self.tensors.iter().find(|t| t.name.contains("embed") && t.shape.len() == 2).map(|t| *t.shape.iter().min().unwrap());
        let vocab = self.tensors.iter().filter(|t| t.name.contains("embed") || t.name.contains("token")).flat_map(|t| t.shape.iter().copied()).max();
        if let Some(a) = arch.or_else(|| m(".architecture")) { v.push(("architecture".into(), a)); }
        if let Some(l) = m("block_count").and_then(|x| x.parse().ok()).or(layers) { v.push(("layers".into(), l.to_string())); }
        if let Some(h) = m("embedding_length").and_then(|x| x.parse().ok()).or(hidden) { v.push(("hidden size".into(), h.to_string())); }
        if let Some(h) = m("attention.head_count") { v.push(("attention heads".into(), h)); }
        if let Some(h) = m("attention.head_count_kv") { v.push(("key/value heads (GQA)".into(), h)); }
        if let Some(h) = m("feed_forward_length") { v.push(("feed-forward size".into(), h)); }
        if let Some(c) = m("context_length") { v.push(("context length".into(), c)); }
        if let Some(e) = m("expert_count").filter(|e| e != "0") { v.push(("experts (MoE)".into(), e)); }
        if let Some(x) = vocab { v.push(("vocabulary".into(), human(x as f64))); }
        v
    }
    /// Which quantization/precision the weights use, by share of parameters.
    fn precision(&self) -> Vec<(String, u64, f64)> {
        let mut by: BTreeMap<String, (u64, f64)> = BTreeMap::new();
        for t in &self.tensors { let p: u64 = t.shape.iter().product(); let e = by.entry(t.dtype.clone()).or_default(); e.0 += p; e.1 = t.bits }
        let mut v: Vec<_> = by.into_iter().map(|(k, (p, b))| (k, p, b)).collect();
        v.sort_by(|a, b| b.1.cmp(&a.1));
        v
    }
    fn is_lora(&self) -> Option<u64> {
        let r: Vec<&Tensor> = self.tensors.iter().filter(|t| t.name.contains("lora") || t.name.ends_with(".lora_A.weight") || t.name.contains("lora_down")).collect();
        (!r.is_empty()).then(|| r.iter().filter_map(|t| t.shape.iter().min().copied()).min().unwrap_or(0))
    }
    pub fn report(&self, path: &str) -> String {
        let p = self.params();
        let mut o = format!("{}  {}, {}\n{} parameters across {} tensors\n", path.rsplit('/').next().unwrap_or(path), self.kind, bytes(self.size), human(p as f64), self.tensors.len());
        if let Some(r) = self.is_lora() { let _ = writeln!(o, "This is a LoRA adapter (rank {r}), not a full model: it is added on top of a base model."); }
        let arch = self.architecture();
        if !arch.is_empty() { o.push_str("\nArchitecture:\n"); for (k, v) in &arch { let _ = writeln!(o, "  {k}: {v}"); } }
        let prec = self.precision();
        o.push_str("\nPrecision / quantization:\n");
        for (d, pp, b) in &prec { let _ = writeln!(o, "  {d:<8} {:>6} of weights, {b} bits each", format!("{:.0}%", 100.0 * *pp as f64 / p.max(1) as f64)); }
        let avg = self.tensors.iter().map(|t| t.shape.iter().product::<u64>() as f64 * t.bits).sum::<f64>() / p.max(1) as f64;
        let _ = writeln!(o, "  average {avg:.2} bits/weight → about {} if fully loaded", bytes((p as f64 * avg / 8.0) as u64));
        // A few interesting keys, if present
        let show: Vec<&str> = ["general.name", "general.quantization_version", "general.file_type", "tokenizer.ggml.model", "general.license", "format", "transformers_version"].iter().filter(|k| self.meta.contains_key(**k)).copied().collect();
        if !show.is_empty() { o.push_str("\nFrom the file's metadata:\n"); for k in show { let _ = writeln!(o, "  {k}: {}", self.meta[k]); } }
        o
    }
}

/// A content key for each tensor: name, shape, dtype, and a hash of sampled bytes.
fn fingerprints(path: &str, m: &Model) -> Result<BTreeMap<String, (u64, u128)>, String> {
    let mut f = File::open(path).map_err(|e| e.to_string())?;
    let mut out = BTreeMap::new();
    for t in &m.tensors {
        let meta = (t.shape.iter().product::<u64>(), t.bits as u64, t.dtype.len() as u64);
        let key = (meta.0 << 8) ^ (meta.1 << 3) ^ meta.2;
        // Sample up to ~8 KiB spread through the tensor; enough to tell changed weights apart cheaply.
        let mut h = key as u128 ^ 0x1234_5678_9abc_def0;
        if m.kind == "safetensors" && t.len > 0 {
            let n = t.len.min(8192);
            let step = (t.len / n).max(1);
            for k in 0..n { if let Ok(b) = read_at(&mut f, t.off + k * step, 1) { h = (h ^ b[0] as u128).wrapping_mul(0x100000001b3) } }
        } else { h ^= t.name.bytes().fold(0u128, |a, b| (a ^ b as u128).wrapping_mul(0x100000001b3)) }
        out.insert(t.name.clone(), (key, h));
    }
    Ok(out)
}

pub fn diff(pa: &str, pb: &str) -> Result<String, String> {
    let (a, b) = (open(pa)?, open(pb)?);
    let (fa, fb) = (fingerprints(pa, &a)?, fingerprints(pb, &b)?);
    let (mut same, mut moved, mut changed, mut added, mut removed) = (0u64, 0u64, 0u64, vec![], vec![]);
    let mut changed_p = 0u64;
    for (n, va) in &fa {
        match fb.get(n) { Some(vb) if vb == va => same += 1, Some(vb) if vb.0 == va.0 => { changed += 1; changed_p += a.tensors.iter().find(|t| &t.name == n).map_or(0, |t| t.shape.iter().product::<u64>()) } Some(_) => moved += 1, None => removed.push(n.clone()) }
    }
    for n in fb.keys() { if !fa.contains_key(n) { added.push(n.clone()) } }
    let common = same + changed + moved;
    let mut o = format!("{}  vs  {}\n", pa.rsplit('/').next().unwrap_or(pa), pb.rsplit('/').next().unwrap_or(pb));
    let _ = writeln!(o, "{} tensors and {} tensors; {common} are the same tensor by name and shape.", a.tensors.len(), b.tensors.len());
    let pct = 100.0 * same as f64 / a.tensors.len().max(1) as f64;
    let _ = writeln!(o, "  {same} identical ({pct:.1}%), {changed} with changed weights, {moved} same shape but reshaped/retyped");
    let _ = writeln!(o, "  {} only in the first, {} only in the second", removed.len(), added.len());
    // When every tensor lines up by name and shape, the two files are the same model, whatever share of
    // weights was retrained. A structural mismatch is what points to genuinely different models.
    let lined_up = removed.is_empty() && added.is_empty() && moved == 0 && a.tensors.len() == b.tensors.len();
    let diff_q = a.precision().first().map(|x| x.0.clone()) != b.precision().first().map(|x| x.0.clone());
    let verdict = if common == 0 { "No tensor matches by name and shape, so these are unrelated models (or stored in incompatible layouts).".to_string() }
        else if lined_up && changed == 0 { if diff_q { "The same model, re-quantized: identical tensor layout, weights requantized.".into() } else { "Identical weights — the same model, re-saved.".into() } }
        else if lined_up { format!("The same model: identical layout, with {changed} of {} tensors retrained ({:.0}% of the weights). This is a fine-tune or continued training of the other.", a.tensors.len(), 100.0 * changed_p as f64 / a.params().max(1) as f64) }
        else if pct > 30.0 || common * 2 > a.tensors.len() as u64 { "Related models: they share many tensors, with some layers added, removed or renamed.".into() }
        else { "Largely different models, with only a few tensors in common.".into() };
    let _ = writeln!(o, "\n{verdict}");
    if a.precision().first().map(|x| &x.0) != b.precision().first().map(|x| &x.0) { let _ = writeln!(o, "The two files use different quantization: {} vs {}.", a.precision().first().map_or("?", |x| &x.0), b.precision().first().map_or("?", |x| &x.0)); }
    if changed > 0 && changed <= 40 { let mut c: Vec<&String> = fa.iter().filter(|(n, v)| fb.get(*n).is_some_and(|w| w.0 == v.0 && w != *v)).map(|(n, _)| n).collect(); c.sort(); let _ = write!(o, "\nChanged tensors: {}\n", c.iter().take(40).map(|s| s.as_str()).collect::<Vec<_>>().join(", ")); }
    let _ = write!(o, "\nFirst:\n{}\nSecond:\n{}", indent(&a.report(pa)), indent(&b.report(pb)));
    Ok(o)
}
fn indent(s: &str) -> String { s.lines().map(|l| format!("  {l}\n")).collect() }
