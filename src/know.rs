//! What ERE remembers between runs. Everything is keyed by a function's fingerprint (its code with
//! addresses removed), so a name learned in one build is found again in the next one.
//!   known.bin       names learned from files that have symbols (sorted, memory-mapped)
//!   findings.jsonl  names and notes you or your agent recorded (append-only)
//!   log.jsonl       timings of past calls: tool, size, time. No paths, no queries.
use crate::elf::{Elf, Func};
use std::{fs, io::Write, path::PathBuf};
use crate::fast::{HashMap};

/// Smaller functions are too alike for their code alone to identify them.
pub const MIN_BYTES: u64 = 48;

pub fn home() -> PathBuf {
    std::env::var_os("ERE_HOME").map(PathBuf::from).unwrap_or_else(|| PathBuf::from(std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")).unwrap_or_default()).join(".ere"))
}
fn append(file: &str, line: &str) -> Result<(), String> {
    let h = home();
    fs::create_dir_all(&h).map_err(|e| format!("{}: {e}", h.display()))?;
    let mut f = fs::OpenOptions::new().create(true).append(true).open(h.join(file)).map_err(|e| e.to_string())?;
    f.write_all(format!("{line}\n").as_bytes()).map_err(|e| e.to_string())
}

pub struct Known { map: Option<memmap2::Mmap>, n: usize }
const ROW: usize = 24;
impl Known {
    pub fn load() -> Known {
        // SAFETY: private read-only map of a file that is only ever replaced by rename.
        let map = fs::File::open(home().join("known.bin")).ok().and_then(|f| unsafe { memmap2::Mmap::map(&f) }.ok()).filter(|m| m.len() >= 16 && &m[..8] == b"EREKNOW1");
        let n = map.as_ref().map_or(0, |m| u64::from_le_bytes(m[8..16].try_into().unwrap()) as usize);
        if map.as_ref().is_some_and(|m| n.checked_mul(ROW).is_none_or(|x| x + 16 > m.len())) { return Known { map: None, n: 0 } }
        Known { map, n }
    }
    pub fn len(&self) -> usize { self.n }
    fn row(&self, i: usize) -> (u128, &str) {
        let m = self.map.as_ref().unwrap();
        let r = &m[16 + i * ROW..16 + (i + 1) * ROW];
        let (o, l) = (u32::from_le_bytes(r[16..20].try_into().unwrap()) as usize, u32::from_le_bytes(r[20..24].try_into().unwrap()) as usize);
        (u128::from_le_bytes(r[..16].try_into().unwrap()), m.get(16 + self.n * ROW + o..).and_then(|x| x.get(..l)).and_then(|x| std::str::from_utf8(x).ok()).unwrap_or(""))
    }
    /// The name for a fingerprint. An empty name marks one that several functions share.
    pub fn get(&self, p: u128) -> Option<&str> {
        let (mut lo, mut hi) = (0, self.n);
        while lo < hi { let m = (lo + hi) / 2; if self.row(m).0 < p { lo = m + 1 } else { hi = m } }
        (lo < self.n && self.row(lo).0 == p).then(|| self.row(lo).1).filter(|s| !s.is_empty())
    }
    /// Merge names in. A fingerprint that turns up with two different names is kept as ambiguous, never guessed.
    pub fn learn(&self, new: impl Iterator<Item = (u128, String)>) -> Result<usize, String> {
        let mut m: HashMap<u128, String> = (0..self.n).map(|i| { let r = self.row(i); (r.0, r.1.to_string()) }).collect();
        let before = m.values().filter(|s| !s.is_empty()).count();
        for (p, n) in new { m.entry(p).and_modify(|o| if *o != n { o.clear() }).or_insert(n); }
        let after = m.values().filter(|s| !s.is_empty()).count();
        let mut v: Vec<_> = m.into_iter().collect();
        v.sort_unstable_by_key(|x| x.0);
        let mut out = b"EREKNOW1".to_vec();
        out.extend((v.len() as u64).to_le_bytes());
        let mut o = 0u32;
        for (p, n) in &v { out.extend(p.to_le_bytes()); out.extend(o.to_le_bytes()); out.extend((n.len() as u32).to_le_bytes()); o += n.len() as u32 }
        for (_, n) in &v { out.extend(n.as_bytes()) }
        let h = home();
        fs::create_dir_all(&h).map_err(|e| format!("{}: {e}", h.display()))?;
        let tmp = h.join(format!("known.{}.tmp", std::process::id()));
        fs::write(&tmp, out).and_then(|_| fs::rename(&tmp, h.join("known.bin"))).map_err(|e| e.to_string())?;
        Ok(after.saturating_sub(before))
    }
}

pub struct Note { pub name: String, pub why: String }
#[derive(Default)]
pub struct Notes { by_print: HashMap<u128, Note>, by_place: HashMap<(String, u64), Note> }
impl Notes {
    pub fn load() -> Notes {
        let mut n = Notes::default();
        for l in fs::read_to_string(home().join("findings.jsonl")).unwrap_or_default().lines() {
            let Ok(v) = serde_json::from_str::<serde_json::Value>(l) else { continue };
            let s = |k: &str| v[k].as_str().unwrap_or("").to_string();
            let mk = || Note { name: s("name"), why: s("why") };
            if let (Ok(p), Some(size)) = (u128::from_str_radix(&s("print"), 16), v["size"].as_u64()) && size >= MIN_BYTES { n.by_print.insert(p, mk()); }
            if let Ok(a) = u64::from_str_radix(s("address").trim_start_matches("0x"), 16) { n.by_place.insert((s("file"), a), mk()); }
        }
        n
    }
    pub fn get(&self, id: &str, f: Func, p: u128) -> Option<&Note> {
        self.by_place.get(&(id.to_string(), f.start)).or_else(|| (f.end - f.start >= MIN_BYTES).then(|| self.by_print.get(&p)).flatten())
    }
}
pub fn note(e: &Elf, f: Func, p: u128, name: &str, why: &str) -> Result<(), String> {
    append("findings.jsonl", &serde_json::json!({ "file": e.id(), "address": format!("{:#x}", f.start), "size": f.end - f.start, "print": format!("{p:032x}"), "name": name, "why": why }).to_string())
}

pub fn log(tool: &str, bytes: u64, ms: f64, results: usize, err: Option<&str>, unknown: Option<f64>) {
    if std::env::var_os("ERE_NO_LOG").is_some() { return }
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs());
    let mut v = serde_json::json!({ "t": t, "v": env!("CARGO_PKG_VERSION"), "tool": tool, "mb": (bytes as f64 / 1e5).round() / 10.0, "ms": (ms * 100.0).round() / 100.0, "results": results });
    if let Some(e) = err { v["error"] = e.into() }
    if let Some(u) = unknown { v["unknown_pct"] = ((u * 10.0).round() / 10.0).into() }
    let _ = append("log.jsonl", &v.to_string());
}
pub fn stats() -> String {
    let mut by: HashMap<String, Vec<(f64, f64)>> = HashMap::default();
    let mut errs: HashMap<String, usize> = HashMap::default();
    let mut unk = vec![];
    for l in fs::read_to_string(home().join("log.jsonl")).unwrap_or_default().lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(l) else { continue };
        if let Some(e) = v["error"].as_str() { *errs.entry(e.into()).or_default() += 1; continue }
        by.entry(v["tool"].as_str().unwrap_or("?").into()).or_default().push((v["ms"].as_f64().unwrap_or(0.0), v["mb"].as_f64().unwrap_or(0.0)));
        if let Some(u) = v["unknown_pct"].as_f64() { unk.push(u) }
    }
    let mut o = String::from("tool        calls   median      p95     slowest\n");
    let mut k: Vec<_> = by.into_iter().collect();
    k.sort_by_key(|x| std::cmp::Reverse(x.1.len()));
    for (t, mut v) in k {
        v.sort_by(|a, b| a.0.total_cmp(&b.0));
        let s = v[v.len() - 1];
        o += &format!("{t:10} {:6} {:6.1}ms {:6.1}ms  {:6.1}ms on a {:.1} MB file\n", v.len(), v[v.len() / 2].0, v[(v.len() * 95 / 100).min(v.len() - 1)].0, s.0, s.1);
    }
    let mut e: Vec<_> = errs.into_iter().collect();
    e.sort_by_key(|x| std::cmp::Reverse(x.1));
    for (m, n) in e { o += &format!("failed {n}x: {m}\n") }
    if let (Some(a), Some(b)) = (unk.first(), unk.last()) { o += &format!("unknown functions: {a:.1}% in the first report, {b:.1}% in the latest\n") }
    o + &format!("names learned: {}\n", Known::load().len())
}
