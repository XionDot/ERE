mod elf;
mod fast;
mod go;
mod ident;
mod isa;
mod object;
mod macho;
mod pe;
mod drive;
mod a64;
mod ir;
mod lift;
mod rv;
mod mips;
mod ppc;
mod x86;
mod dec;
mod tidy;
mod cgen;
mod code;
mod algo;
mod disk;
mod gui;
mod publish;
mod site;
mod what;
mod pyops;
mod arm;
mod emu;
mod facts;
mod know;
mod len;
mod mcp;
mod print;
mod scan;
mod weights;
mod spec;
use elf::{Elf, Func};
use scan::{Kind, Ref};
use std::{fmt::Write as _, io::Write as _};
use crate::fast::{HashMap, HashSet};

pub const HELP: &str = "Sqetch (ERE engine): everything, reverse engineered.

  ere gui       [file]                   open the app in your browser
  ere identify  <file>                   what any file is, and what is inside it
  ere report    <file>                   what is known, what is not, and what to look at next
  ere functions <file>                   every function, with what is known about it
  ere find      <file> <text>            strings containing text, and the functions that use them
  ere callers   <file> <name|0xaddr>     who calls, jumps to or takes the address of a function
  ere show      <file> <name|0xaddr>     a function's instructions, with names and strings filled in
  ere decompile <file> <name|0xaddr>     a function as C. --deep adds everything it calls; --check
                                         compiles the C and compares it with the original
  ere diff      <old> <new>              what changed between two builds
  ere cases     <file> <fn> <signature>  test cases that capture a function's behaviour
  ere verify    <file> <fn> <sig> -- CMD check that a rewrite (CMD) matches the original
  ere rewrite   <file> <fn> <sig> --model M   have an LLM rewrite a function, tested until it matches. M is a
                                         command that reads a prompt, or a service: https://host/v1#model
  ere unpack    <file> <folder>          write out the parts of a firmware image or archive
  ere model     <file>                   architecture, size and quantization of model weights
  ere model-diff <a> <b>                 whether one model derives from another, and what changed
  ere site      <url> [script]           how a website is built: frameworks, files, services, fonts,
                                         colours; with a script's name, that file laid out to read
  ere publish   <folder> [name]          put your own page online with Cloudflare Pages
  ere learn     <file>...                remember the names in files that have symbols
  ere note      <file> <0xaddr> <name> [why]   record what a function is; later builds inherit it
  ere stats                              how fast it has been on your files, and what failed
  ere mcp                                serve the same tools to an agent over stdio

A part inside a file works anywhere a file does: firmware.fd::DxeCore, app.jar::Main.class, flash.bin::0x40000.
Options: --json (identify, functions, find, callers, site), --limit N, --raw thumb:0x8000000 (bare code without a header).
The files you open are only ever read, never run on your machine.
Functions to run are described by a signature; `ere cases` with a wrong one shows the format.";

/// Prints a time line when SQETCH_TIME is set.
pub fn tick(l: &str) {
    static T: std::sync::OnceLock<(std::time::Instant, bool)> = std::sync::OnceLock::new();
    let t = T.get_or_init(|| (std::time::Instant::now(), std::env::var_os("SQETCH_TIME").is_some()));
    if t.1 { eprintln!("{:8.2} ms {l}", t.0.elapsed().as_secs_f64() * 1e3) }
}
pub fn js(s: &[u8]) -> String { serde_json::to_string(&String::from_utf8_lossy(s)).unwrap() }
fn text(b: u8) -> bool { (32..127).contains(&b) || matches!(b, 9 | 10 | 13) || b >= 128 }

struct Hit { start: u64, end: u64, at: u64, nul: bool, wide: bool }
const SHORT: usize = 2048;

/// Grow the match at `p` to the whole run of valid UTF-8 text around it.
fn run(d: &[u8], p: usize) -> (usize, usize) {
    let mut a = d[..p].iter().rposition(|&b| !text(b)).map_or(0, |x| x + 1);
    let mut z = p + d[p..].iter().position(|&b| !text(b)).unwrap_or(d.len() - p);
    while let Err(e) = std::str::from_utf8(&d[a..z]) {
        let bad = a + e.valid_up_to();
        if bad < p { a = bad + e.error_len().unwrap_or(1) } else { z = bad }
    }
    (a, z)
}

fn hits(e: &Elf, needle: &[u8]) -> (Vec<Hit>, Vec<Ref>) {
    let mut hits: Vec<Hit> = vec![];
    if needle.is_empty() { return (hits, vec![]) }
    // Windows programs keep most of their text two bytes to a letter.
    let wide: Vec<u8> = std::str::from_utf8(needle).map_or(vec![], |s| s.encode_utf16().flat_map(|u| u.to_le_bytes()).collect());
    for s in e.segs.iter() {
        let d = &e.data[s.off..s.off + s.len];
        let code = |p: usize| s.exec && e.func_at(s.va + p as u64).is_some();
        let (mut open, mut prev) = (0, (0, 0));
        for p in memchr::memmem::find_iter(d, needle) {
            // A later match in the same short C string: the linker may have merged a string that
            // starts between the two, so remember the last match, not the first.
            if p < open { hits.last_mut().unwrap().at = s.va + p as u64; continue }
            if code(p) { continue }
            let (a, z) = if p < prev.1 { prev } else { run(d, p) };
            prev = (a, z);
            let nul = (a == 0 || d[a - 1] == 0) && d.get(z).is_none_or(|&b| b == 0);
            if nul && z - a < SHORT { open = z }
            hits.push(Hit { start: s.va + a as u64, end: s.va + z as u64, at: s.va + p as u64, nul, wide: false });
        }
        if e.format != "PE" || wide.len() < 4 { continue }
        let mut open = 0;
        for p in memchr::memmem::find_iter(d, &wide) {
            if p < open { hits.last_mut().unwrap().at = s.va + p as u64; continue }
            if p % 2 != 0 || code(p) { continue }
            let ok = |k: usize| d.get(k..k + 2).is_some_and(|x| { let u = u16::from_le_bytes([x[0], x[1]]); u >= 32 && !(0xd800..0xf900).contains(&u) || matches!(u, 9 | 10 | 13) });
            let (mut a, mut z) = (p, p + wide.len());
            while a >= 2 && ok(a - 2) { a -= 2 }
            while ok(z) { z += 2 }
            open = z;
            hits.push(Hit { start: s.va + a as u64, end: s.va + z as u64, at: s.va + p as u64, nul: true, wide: true });
        }
    }
    let mut r: Vec<(u64, u64)> = hits.iter().map(|h| (if h.nul && h.end - h.start < 1 << 16 { h.start } else { h.start.max(h.at.saturating_sub(4096)) }, h.at + 1)).collect();
    r.sort_unstable();
    let mut m: Vec<(u64, u64)> = vec![];
    for x in r { match m.last_mut() { Some(l) if x.0 <= l.1 => l.1 = l.1.max(x.1), _ => m.push(x) } }
    tick("text found");
    let refs = scan::refs(e, &m);
    tick("references found");
    (hits, refs)
}

pub struct Found { pub address: u64, pub text: String, pub refs: Vec<Ref> }
pub fn find(e: &Elf, t: &str) -> Vec<Found> {
    let (hits, refs) = hits(e, t.as_bytes());
    let mut seen = HashSet::default();
    let mut out = vec![];
    for h in hits {
        let a = refs.partition_point(|r| r.target < h.start);
        let z = refs.partition_point(|r| r.target <= h.at);
        let mut rs = &refs[a..z];
        let (mut start, mut end) = (h.start, h.end);
        // Rust and Go pack strings back to back with no NUL between them. There, the
        // references themselves mark where each string starts.
        let packed = !h.wide && (!h.nul || ((h.end - h.start) as usize >= SHORT && rs.iter().any(|r| r.target != h.start)));
        if packed {
            if let Some(l) = rs.last() { start = l.target; rs = &rs[rs.partition_point(|r| r.target < start)..]; }
            else { start = h.start.max(h.at.saturating_sub(40)) }
            end = refs.get(z).map_or(end, |r| r.target.min(end)).min(h.at + 160);
        }
        if seen.insert(start) { out.push(Found { address: start, text: { let b = e.slice(start, end.max(h.at)).unwrap_or(b""); if h.wide { String::from_utf16_lossy(&b.chunks_exact(2).map(|x| u16::from_le_bytes([x[0], x[1]])).collect::<Vec<_>>()) } else { String::from_utf8_lossy(b).into_owned() } }, refs: rs.to_vec() }) }
    }
    out
}

/// Addresses a name can be reached at: its definition, its import slots and its PLT stubs.
fn resolve(e: &Elf, who: &str) -> Result<Vec<u64>, String> {
    if let Some(h) = who.strip_prefix("0x") { return Ok(vec![u64::from_str_radix(h, 16).map_err(|_| format!("bad address {who}"))?]) }
    let mut t = vec![];
    e.symbols(|n, v, def| if def && v != 0 && n == who.as_bytes() { t.push(v) });
    let (names, at) = e.imports();
    if let Some(i) = names.iter().position(|n| n == who) { t.extend(at.iter().filter(|x| *x.1 == i as u32).map(|x| *x.0)) }
    if t.is_empty() {
        // Fall back to names that are not in the file itself, and to C++ and Rust names as people write them.
        let same = |n: &str| n == who || { let d = facts::demangle(n); d == who || d.split('(').next() == Some(who) };
        e.symbols(|n, v, def| if def && v != 0 && matches!(n.first(), Some(b'_' | b'?')) && same(&String::from_utf8_lossy(n)) { t.push(v) });
        t.extend(at.iter().filter(|x| names[*x.1 as usize].starts_with(['_', '?']) && same(&names[*x.1 as usize])).map(|x| *x.0));
    }
    if t.is_empty() { let x = facts::all(e); t.extend(x.facts.iter().zip(&x.funcs).filter(|(a, _)| a.name.as_ref().is_some_and(|n| n.0 == who)).map(|(_, f)| f.start)); }
    t.sort_unstable();
    t.dedup();
    if t.is_empty() { Err(format!("no function or import named {who}")) } else { Ok(t) }
}
pub fn callers(e: &Elf, who: &str) -> Result<Vec<Ref>, String> {
    let bit = (e.arch == elf::Arch::Arm) as u64; // a pointer to Thumb code has its lowest bit set
    // A range asks who uses any part of a table or structure.
    if let Some((a, b)) = who.strip_prefix("0x").and_then(|w| w.split_once("-0x")) && let (Ok(a), Ok(b)) = (u64::from_str_radix(a, 16), u64::from_str_radix(b, 16)) && a < b { return Ok(scan::refs(e, &[(a, b)])) }
    let mut t: Vec<(u64, u64)> = resolve(e, who)?.into_iter().map(|a| (a, a + 1 + bit)).collect();
    t.sort_unstable();
    t.dedup_by(|b, a| b.0 < a.1);
    Ok(scan::refs(e, &t).into_iter().filter(|r| !e.is_stub(r.site)).collect())
}
fn parents(e: &Elf, rs: &[&Ref]) -> HashMap<u64, u64> {
    let mut f: Vec<(u64, u64)> = rs.iter().filter(|r| r.func != 0).map(|r| (r.func, r.fend)).collect();
    f.sort_unstable();
    f.dedup();
    scan::parents(e, &f)
}
/// Names for just these functions, from every source ERE has.
pub fn names(e: &Elf, fs: impl Iterator<Item = u64>) -> HashMap<u64, String> {
    let want: HashSet<u64> = fs.collect();
    let mut m = HashMap::default();
    if want.is_empty() { return m }
    e.symbols(|n, v, def| if def && want.contains(&v) { m.entry(v).or_insert_with(|| facts::demangle(&String::from_utf8_lossy(n))); });
    let (known, notes) = (know::Known::load(), know::Notes::load());
    let id = e.id();
    let mut buf = vec![];
    for &a in &want {
        let Some(f) = e.func_at(a).filter(|f| f.start == a) else { continue };
        let Some(p) = print::print(e, f, &mut buf) else { continue };
        if let Some(n) = notes.get(&id, f, p) { m.insert(a, n.name.clone()); }
        else if !m.contains_key(&a) && f.end - f.start >= know::MIN_BYTES && let Some(n) = known.get(p) { m.insert(a, n.into()); }
    }
    m
}
fn kind(k: Kind) -> &'static str { match k { Kind::Call => "call", Kind::Jump | Kind::Branch => "jump", Kind::Addr => "address" } }

fn json_refs(rs: &[Ref], ps: &HashMap<u64, u64>, o: &mut String) {
    for (i, r) in rs.iter().enumerate() {
        let _ = write!(o, "{}{{\"function\":\"{:#x}\",\"end\":\"{:#x}\",\"site\":\"{:#x}\",\"kind\":\"{}\"", if i > 0 { "," } else { "" }, r.func, r.fend, r.site, kind(r.kind));
        if let Some(p) = ps.get(&r.func) { let _ = write!(o, ",\"parent\":\"{p:#x}\""); }
        o.push('}');
    }
}
/// One line per function: where it is, what it is called, and the exact instructions.
fn text_refs(rs: &[&Ref], ps: &HashMap<u64, u64>, nm: &HashMap<u64, String>, limit: usize, pad: &str, o: &mut String) {
    let mut g: Vec<(u64, Vec<&Ref>)> = vec![];
    for r in rs { let f = *ps.get(&r.func).unwrap_or(&r.func); match g.iter_mut().rev().take(8).find(|x| x.0 == f) { Some(x) => x.1.push(r), None => g.push((f, vec![r])) } }
    for (f, r) in g.iter().take(limit) {
        if *f == 0 { o.push_str(pad); o.push_str("code outside any known function, unconfirmed:"); }
        else { let _ = write!(o, "{pad}{f:#x}{}", nm.get(f).map_or(String::new(), |n| format!(" {n}"))); }
        let _ = writeln!(o, " at {}{}", r.iter().take(6).map(|r| format!("{:#x}{}", r.site, match r.kind { Kind::Addr => "", k => if kind(k) == "call" { " call" } else { " jump" } })).collect::<Vec<_>>().join(", "), if r.len() > 6 { format!(" and {} more", r.len() - 6) } else { String::new() });
    }
    if g.len() > limit { let _ = writeln!(o, "{pad}… {} more functions", g.len() - limit); }
}

/// Accepts a name or any address inside the function.
fn target(e: &Elf, who: &str) -> Result<Func, String> {
    let mut last = Err(format!("{who} is not inside any function"));
    for a in resolve(e, who)? { if let Some(f) = e.func_at(a) { last = Ok(f); if f.start == a { break } } }
    last
}
/// C for one function, with what could not be translated listed on top.
/// Every function, with what is known about each: where, how big, its name and where the name comes from, how often it is called.
fn functions(e: &Elf, opt: &Opt) -> (String, usize) {
    let x = facts::all(e); let imp = &e.imports().0; let n = opt.limit.unwrap_or(if opt.json { usize::MAX } else { 60 });
    let mut o = String::new(); let mut c = 0;
    if opt.json {
        let l = |v: &[String]| v.iter().map(|s| js(s.as_bytes())).collect::<Vec<_>>().join(",");
        let _ = write!(o, "{{\"format\":{},\"arch\":{},\"about\":{},\"size\":{},\"entry\":\"{:#x}\",\"guessed\":{},\"notes\":[{}],\"can\":[{}],\"places\":[{}],\"sections\":[{}],\"functions\":[", js(e.format.as_bytes()), js(e.arch.name().as_bytes()), js(e.describe().as_bytes()), e.data.len(), e.entry, e.guessed(), l(&e.notes), facts::can(e, &x).iter().map(|c| format!("[{},[{}]]", js(c.0.as_bytes()), c.1.iter().map(|h| format!("[{},{}]", js(h.1.as_bytes()), h.0)).collect::<Vec<_>>().join(","))).collect::<Vec<_>>().join(","), e.segs.iter().map(|s| format!("[{},{},{},{}]", s.va, s.off, s.len, s.exec)).collect::<Vec<_>>().join(","), e.secs.iter().filter(|s| s.len > 0 && !s.name.is_empty()).map(|s| format!("[{},{},{},{}]", js(s.name.as_bytes()), s.va, s.off, s.len)).collect::<Vec<_>>().join(","));
    }
    for (f, x) in x.funcs.iter().zip(&x.facts) {
        c += 1; if c > n { continue }
        if !opt.json { let _ = writeln!(o, "{}", x.line(*f, imp)); continue }
        let _ = write!(o, "{}{{\"address\":\"{:#x}\",\"size\":{},\"callers\":{},\"calls\":{},\"level\":\"{}\"", if c > 1 { "," } else { "" }, f.start, f.end - f.start, x.callers, x.calls.len(), match x.level() { facts::Level::Named => "named", facts::Level::Located => "located", facts::Level::Described => "described", _ => "unknown" });
        if let Some((s, src)) = &x.name { let _ = write!(o, ",\"name\":{},\"from\":\"{}\"", js(facts::clip(&facts::demangle(s), 200).as_bytes()), src.text()); }
        if !x.why.is_empty() { let _ = write!(o, ",\"note\":{}", js(x.why.as_bytes())); }
        if x.piece_of.is_some() { o.push_str(",\"piece\":true") }
        if let Some(s) = x.source.as_ref().or(x.probably.as_ref()) { let _ = write!(o, ",\"source\":{}", js(s.as_bytes())); }
        if !x.uses.is_empty() { let _ = write!(o, ",\"uses\":{}", js(x.uses.join(", ").as_bytes())); }
        if x.name.is_none() { if !x.uses.is_empty() { let _ = write!(o, ",\"hint\":{}", js(format!("uses {}", x.uses.join(", ")).as_bytes())); } else if let Some(s) = x.strings.first() { let _ = write!(o, ",\"hint\":{}", js(facts::clip(s, 60).as_bytes())); } else if let Some(&i) = x.imports.first() { let _ = write!(o, ",\"hint\":{}", js(format!("calls {}", imp[i as usize]).as_bytes())); } }
        o.push('}');
    }
    if opt.json { o.push_str("]}\n") } else if c > n { let _ = writeln!(o, "… {} more (use --limit)", c - n); }
    (o, c)
}
fn each_number(e: &ir::E, f: &mut dyn FnMut(u64)) { if let ir::E::K(v) = e { f(*v) } e.parts(&mut |p| each_number(p, f)) }
/// A function and, if asked, everything it calls, ready to print as C.
fn tree<'a>(e: &'a Elf, f: Func, handed: bool) -> Result<Vec<dec::Dec<'a>>, String> {
    let mut v = vec![dec::Dec::new(e, f)?]; let mut seen = HashSet::from_iter([f.start]); let mut i = 0;
    while i < v.len() && v.len() < 200 { let mut next: Vec<u64> = v[i].b.iter().flat_map(|b| &b.d).filter_map(|x| if let dec::D::Call(_, dec::Tgt::At(a), _) = x { Some(*a) } else { None }).collect();
        // Functions it hands on by address.
        if handed && i == 0 { for b in &mut v[i].b { for x in &mut b.d { dec::each_d(x, &mut |e2| each_number(e2, &mut |k| if k > 0xfff && e.is_code(k) { next.push(k) })) } } }
        for a in next { let a = if e.arch == elf::Arch::Arm { a & !1 } else { a }; if let Some(g) = e.func_at(a) && g.start == a && seen.insert(a) && let Ok(d) = dec::Dec::new(e, g) { v.push(d) } } i += 1 }
    tick("read all");
    // Each function was read with a quick look at what it calls. Now that all are known, read those again that were told wrong.
    let mut before: Option<(HashMap<u64, dec::Proto>, Vec<usize>)> = None;
    for _ in 0..6 {
        let known: HashMap<u64, dec::Proto> = v.iter().map(|d| (d.f.start, d.outward())).collect(); let bad: Vec<usize> = (0..v.len()).filter(|i| v[*i].misjudged(&known)).collect(); let had = e.pairs.lock().unwrap().clone(); let bad: Vec<usize> = (0..v.len()).filter(|i| bad.contains(i) || had.contains(&v[*i].f.start) && !v[*i].proto.wide).collect(); if bad.is_empty() { break }
        // Reading them again with the same knowledge says the same again.
        if before.as_ref().is_some_and(|b| b.0 == known && b.1 == bad) { break } before = Some((known.clone(), bad.clone()));
        *e.known.lock().unwrap() = known; for i in bad { if let Ok(d) = dec::Dec::new(e, v[i].f) { v[i] = d } } e.known.lock().unwrap().clear(); tick("read again");
    }
    Ok(v)
}
/// A function as C. `deep`: with everything it calls, so that the result stands on its own.
pub fn decompile(e: &Elf, f: Func, deep: bool) -> Result<String, String> {
    let mut s = format!("// {:#x}, {} bytes of {}\n", f.start, f.end - f.start, e.arch.name());
    let (code, gaps) = if deep { let x = cgen::print_all(tree(e, f, false)?); (x.0, x.1) } else { let o = cgen::print(dec::Dec::new(e, f)?, false); (o.code, o.gaps) };
    for g in &gaps { let _ = writeln!(s, "// not translated: {g}"); }
    s.push_str(&code);
    Ok(s)
}
/// What came of running a function and its decompiled C side by side.
pub struct Proof { pub same: usize, pub both_stopped: usize, pub differ: usize, /** Inputs that made it read past the end of a table. */ pub outside: usize, pub different: Option<String>, pub note: Option<String> }
impl Proof {
    pub fn text(&self) -> String {
        let s = |n: usize| if n == 1 { "" } else { "s" };
        if let Some(d) = &self.different { return format!("DIFFERENT on {} of {} random inputs: {d}", self.differ, self.differ + self.same) }
        if let Some(n) = &self.note { return format!("not checked: {n}") }
        format!("checked: same result and same memory on {} random input{}{}", self.same, s(self.same), if self.both_stopped > 0 { format!("; {} more stopped both versions", self.both_stopped) } else { String::new() } + &if self.outside > 0 { format!("; {} read past the end of a table", self.outside) } else { String::new() })
    }
}
/// One set of inputs: the arguments, and pieces of memory that point to each other.
struct Case { vals: Vec<(char, u64, Vec<u8>)>, linked: bool, nodes: Vec<Vec<u8>>, /** In which piece, how far in, and to which piece. */ links: Vec<(usize, usize, usize)>, /** The same, from the program's own data. */ data: Vec<(usize, u64, usize)> }
struct Ran { /** Which incomplete functions it went through. */ ran: Vec<u64>, stop: emu::Stop, ret: u64, /** What it printed. */ out: Vec<u8>, mem: Vec<Vec<u8>>, /** The program's own data before the run. */ was: Vec<Vec<u8>>, nodes: Vec<u64> }
const NODE: usize = 1024;
/// Memory as programs fill it: mostly zeros and small numbers, sometimes text, sometimes anything.
fn node(rnd: &mut impl FnMut() -> u64, be: bool) -> Vec<u8> {
    let mut v = vec![0u8; NODE]; let how = rnd() % 6;
    if how == 0 { let l = 1 + rnd() as usize % 24; for x in &mut v[..l] { *x = b' ' + (rnd() % 95) as u8 } return v }
    for c in v.chunks_mut(4) { let x = rnd(); let y: u32 = match x % 16 { 0..=8 => 0, 9..=11 => (x >> 8) as u32 % 4, 12 | 13 => (x >> 8) as u32 % 40, 14 if how > 2 => (x >> 8) as u32 & 0x0303_0303, _ if how == 5 => (x >> 8) as u32, _ => 1 }; c.copy_from_slice(&if be { y.to_be_bytes() } else { y.to_le_bytes() }) }
    v
}
fn word(b: &[u8], be: bool) -> u64 { if be { b.iter().fold(0, |a, x| a << 8 | *x as u64) } else { b.iter().rev().fold(0, |a, x| a << 8 | *x as u64) } }
/// Compile the decompiled C with the machine's C compiler, then run it and the original in the sandbox on the same random inputs.
/// Neither is ever run directly, so this is safe for hostile files too.
pub fn prove(e: &Elf, f: Func, count: usize, seed: u64) -> Result<Proof, String> {
    let p = prove_with(e, f, count, seed, false)?;
    // It needs a function that was only handed on by address: bring those along too.
    if p.note.as_ref().is_some_and(|n| n.contains(FOLLOW)) { return prove_with(e, f, count, seed, true) } Ok(p)
}
const FOLLOW: &str = "it calls more functions than the check follows";
fn prove_with(e: &Elf, f: Func, count: usize, seed: u64, handed: bool) -> Result<Proof, String> {
    let none = |n: String| Ok(Proof { same: 0, both_stopped: 0, differ: 0, outside: 0, different: None, note: Some(n) });
    let all = tree(e, f, handed)?; cgen::PAD.with(|p| p.set(true)); let (code, gaps, shape) = cgen::print_all(all); cgen::PAD.with(|p| p.set(false)); tick("written");
    if let Some(g) = gaps.iter().find(|g| !g.starts_with("the function ") && !shape.holes.iter().any(|h| h.0 != f.start && **g == format!("{}, in {}", h.2, h.1))) { return none(format!("the C is incomplete ({g})")) }
    let narrow = e.arch.ptr() == 4;
    let dir = std::env::temp_dir().join(format!("sqetch-{}-{:x}", std::process::id(), f.start)); std::fs::create_dir_all(&dir).map_err(|x| x.to_string())?;
    let (c, so) = (dir.join("a.c"), dir.join("a.so")); std::fs::write(&c, &code).map_err(|x| x.to_string())?;
    let done = |r| { let _ = std::fs::remove_dir_all(&dir); r };
    let cc = std::env::var("CC").unwrap_or("cc".into()); let mut parts = cc.split_whitespace();
    let mut cmd = std::process::Command::new(parts.next().unwrap_or("cc")); cmd.args(parts);
    if narrow && std::env::var_os("CC").is_none() { cmd.arg("-m32"); }
    cmd.args(["-O1", "-w", "-U_FORTIFY_SOURCE", "-Wno-int-conversion", "-Wno-incompatible-pointer-types", "-fwrapv", "-fno-strict-aliasing", "-ffp-contract=off", "-fno-stack-protector", "-shared", "-fPIC", "-o"]).arg(&so).arg(&c).arg("-lm");
    let mut out = match cmd.output() { Ok(o) => o, Err(_) => return done(none(format!("no C compiler ({cc}) on this machine"))) };
    // Where a header already says what a library function looks like, the header is right.
    let mut code = code; for _ in 0..12 { if out.status.success() { break } let t = String::from_utf8_lossy(&out.stderr).into_owned(); let Some(n) = t.lines().filter(|l| l.contains("error")).find_map(|l| l.split_once("conflicting types for ").map(|x| x.1.trim_matches(|c: char| !(c.is_alphanumeric() || c == '_')).split(|c: char| !(c.is_alphanumeric() || c == '_')).next().unwrap_or("").to_string())) else { break };
        let less: String = code.lines().filter(|l| !(l.starts_with("extern ") && if code.contains(&format!(" {n}();")) { l.contains(&format!(" {n}();")) } else { l.contains(&format!(" {n}(")) })).map(|l| l.to_string() + "\n").collect(); if less.len() == code.len() { break } code = less; std::fs::write(&c, &code).map_err(|x| x.to_string())?; match cmd.output() { Ok(o) => out = o, Err(_) => break } }
    if !out.status.success() { let t = String::from_utf8_lossy(&out.stderr); let l = t.lines().find(|l| l.contains("error")).unwrap_or("").to_string(); return done(none(if narrow && t.contains("32") { "this 32-bit function needs a C compiler that can target 32 bits (set CC)".into() } else { format!("the C does not compile: {}", l.rsplit("error: ").next().unwrap_or(&l)) })) }
    tick("compiled");
    let new = match Elf::open(so.to_str().unwrap_or("")) { Ok(x) => x, Err(x) => return done(Err(x)) };
    if e.be != new.be && shape.args.contains(&'p') { return done(none("this processor keeps numbers in memory the other way round; the check needs a C compiler for it (set CC)".into())) }
    let r = (|| -> Result<Proof, String> {
        let g = target(&new, &shape.name)?; let (ia, ib) = (emu::Image::new(e)?, emu::Image::new(&new)?);
        let (mut a, mut b) = (emu::Emu::new(&ia), emu::Emu::new(&ib)); a.quick = shape.quick; a.odd = shape.odd; a.limit = 3_000_000; b.limit = 30_000_000;
        let mut z = seed | 1; let mut rnd = || { z ^= z << 13; z ^= z >> 7; z ^= z << 17; z.wrapping_mul(0x2545_f491_4f6c_dd1d) };
        let mut p = Proof { same: 0, both_stopped: 0, differ: 0, outside: 0, different: None, note: None }; let mut why = String::new(); let t = std::time::Instant::now();
        let z = e.arch.ptr(); let alike = z == new.arch.ptr() && e.be == new.be;
        // The C's copies of the program's data that can change, to compare after each run.
        let mut long: HashMap<u64, u64> = HashMap::default(); new.sizes(|v, n| { long.insert(v, n); });
        let mut at: HashMap<Vec<u8>, u64> = HashMap::default(); new.symbols(|n, v, def| if def { at.insert(n.to_vec(), v); });
        let kept: Vec<(u64, u64, u64, usize)> = if alike { shape.data.iter().filter(|d| d.3 && d.0 >= ia.low).filter_map(|d| at.get(d.2.as_bytes()).or_else(|| at.get(format!("{}_", d.2).as_bytes())).map(|v| { let o = d.0 % z as u64; (d.0 - o, *v - o, (d.1.min(long.get(v).copied().unwrap_or(d.1)) + o).min(4096), o as usize) })).collect() } else { vec![] };
        let mut good: Vec<Case> = vec![]; let mut missed = 0;
        if std::env::var_os("SQETCH_TRACE").is_some() { for k in &kept { eprintln!("kept {:#x} {:#x} {} {}", k.0, k.1, k.2, k.3) } }
        for n in 0..count {
            if t.elapsed().as_secs() > 12 { break }
            let kind = rnd() % 5;
            let vals: Vec<(char, u64, Vec<u8>)> = shape.args.iter().map(|k| match k {
                'p' => { let mut v: Vec<u8> = (0..256).map(|_| rnd() as u8).collect(); match kind { 0 => v.iter_mut().for_each(|x| *x = 0), 1 | 2 => { let l = rnd() as usize % 40; v.iter_mut().for_each(|x| *x = b' ' + *x % 95); v[l] = 0 } 3 => v.iter_mut().enumerate().for_each(|(i, x)| if i % 4 != 0 { *x = 0 } else { *x %= 16 }), _ => {} } (*k, 0, v) }
                'd' => (*k, ((rnd() as i32 as f64) / 1000.0).to_bits(), vec![]), 'f' => (*k, ((rnd() as i16 as f32) / 100.0).to_bits() as u64, vec![]),
                _ => { let x = match rnd() % 6 { 0 => rnd() % 3, 1 | 2 => rnd() % 64, 3 => rnd() % 256, 4 => (rnd() % 300).wrapping_neg(), _ => rnd() }; (*k, if matches!(k, 'l' | 'L') { x } else { x as u32 as u64 }, vec![]) }
            }).collect();
            let mut case = Case { vals, linked: n % 2 == 1 && alike, nodes: vec![], links: vec![], data: vec![] };
            if case.linked { for i in 0..case.vals.len() { if case.vals[i].0 == 'p' { case.vals[i] = ('p', case.nodes.len() as u64, vec![]); case.nodes.push(node(&mut rnd, e.be)) } } }
            let one = |m: &mut emu::Emu, at: u64, abi32: bool, el: &Elf, case: &Case, mine: bool| -> Result<Ran, String> {
                m.reset(0); let mut bufs = vec![]; let mut args = vec![]; let put = |m: &mut emu::Emu, b: &[u8]| m.put(b).map_err(|s| s.text());
                let mut nodes = vec![]; for b in &case.nodes { nodes.push(put(m, b)?) }
                for (i, o, to) in &case.links { let v = nodes[*to]; m.write(nodes[*i] + *o as u64, z, v).map_err(|s| s.text())?; }
                for (d, o, to) in &case.data { let (a, b, ..) = kept[*d]; let v = nodes[*to]; m.write((if mine { a } else { b }) + o, z, v).map_err(|s| s.text())?; }
                for (k, v, b) in &case.vals { args.push(match k { 'p' if b.is_empty() => emu::Av::Int(nodes[*v as usize]), 'p' => { let q = put(m, b)?; bufs.push((q, 256)); emu::Av::Int(q) } 'd' => emu::Av::D(*v), 'f' => emu::Av::F(*v), 'l' | 'L' if abi32 => emu::Av::Wide(*v), 'i' => m.widen(*v, 4, true), 'u' => m.widen(*v, 4, false), _ => emu::Av::Int(*v) }) }
                let mut was = vec![]; for k in &kept { was.push(m.bytes(if mine { k.0 } else { k.1 }, k.2).map_err(|s| s.text())?) }
                if let Some(w) = &mut m.watch { w.loads.clear(); w.file.clear(); }
                m.starts.clear(); let s = m.call(at, &args); let ret = match shape.ret { 'v' => 0, 'd' => m.float_result(true), 'f' => m.float_result(false), 'l' | 'L' => m.result(true), 'p' if alike => m.result(false), 'p' => { let v = m.result(false); if m.is_inside(v) || v > 0xfff && el.mapped(v) { 1 } else { v } } _ => m.result(false) & 0xffff_ffff };
                let w = m.watch.take(); bufs.extend(nodes.iter().map(|q| (*q, NODE as u64))); bufs.extend(kept.iter().map(|k| (if mine { k.0 } else { k.1 }, k.2)));
                let mut o = vec![]; if s == emu::Stop::Returned { for (q, n) in bufs { o.push(m.bytes(q, n).unwrap_or_default()) } } m.watch = w; Ok(Ran { ran: shape.holes.iter().map(|h| h.0).filter(|h| m.starts.contains(h) || m.starts.contains(&(h | 1))).collect(), stop: s, ret, out: std::mem::take(&mut m.out), mem: o, was, nodes })
            };
            // Where the original stops at a pointer that leads nowhere, give it something to point to, and try again.
            if case.linked { a.watch = Some(emu::Watch::default()); for _ in 0..80 {
                let x = one(&mut a, f.entry(), narrow, e, &case, true)?; let emu::Stop::Fault(_, bad) = x.stop else { break }; if case.nodes.len() >= 40 { break }
                let near = |v: u64| bad.wrapping_sub(v) < NODE as u64; let w = a.watch.as_ref().unwrap(); let to = case.nodes.len();
                let slot = w.loads.iter().rev().find_map(|(q, v)| { if !near(*v) { return None } let i = x.nodes.iter().position(|n| *q >= *n && *q - *n <= (NODE - z) as u64)?; ((*q - x.nodes[i]) % z as u64 == 0).then(|| (i, (*q - x.nodes[i]) as usize)) });
                if let Some((i, o)) = slot { case.links.retain(|l| (l.0, l.1) != (i, o)); case.links.push((i, o, to)) }
                else if let Some(i) = case.vals.iter().position(|v| near(v.1) && v.2.is_empty() && (matches!(v.0, 'l' | 'L') && z == 8 || matches!(v.0, 'i' | 'u') && z == 4)) { case.vals[i] = ('p', to as u64, vec![]) }
                else if let Some((d, o)) = w.file.iter().find_map(|q| kept.iter().enumerate().find_map(|(d, k)| (*q >= k.0 && *q + z as u64 <= k.0 + k.2 && (*q - k.0) % z as u64 == 0 && !case.data.iter().any(|c| (c.0, c.1) == (d, *q - k.0))).then(|| (d, *q - k.0))).filter(|(d, o)| near(e.off(kept[*d].0 + o).map_or(0, |p| e.data.get(p..p + z).map_or(0, |b| word(b, e.be)))))) { case.data.push((d, o, to)) }
                else { break } case.nodes.push(node(&mut rnd, e.be));
            } a.watch = None }
            let (x, y) = (one(&mut a, f.entry(), narrow, e, &case, true)?, one(&mut b, g.entry(), new.arch.ptr() == 4, &new, &case, false)?);
            let ok = |s: &emu::Stop| *s == emu::Stop::Returned;
            // What it did after reaching something the C does not have in full says nothing.
            if let Some(h) = shape.holes.iter().find(|h| h.0 != f.start && x.ran.contains(&h.0)) { why = format!("it reaches {}, which is incomplete: {}", h.1, h.2); missed += 1; if missed > 60 && p.same == 0 { break } continue }
            if !ok(&x.stop) { if why.is_empty() || case.linked { why = x.stop.text() } if !ok(&y.stop) { p.both_stopped += 1 } continue }
            if !ok(&y.stop) && !matches!(y.stop, emu::Stop::Fault(..)) { if why.is_empty() || case.linked { why = y.stop.text(); if why.strip_prefix("not simulated: library function ").is_some_and(|n| n.starts_with("sub_") || resolve(e, n).is_ok()) { why = FOLLOW.into() } } continue }
            // One result that is no number is as good as another.
            let nan = match shape.ret { 'd' => f64::from_bits(x.ret).is_nan() && f64::from_bits(y.ret).is_nan(), 'f' => f32::from_bits(x.ret as u32).is_nan() && f32::from_bits(y.ret as u32).is_nan(), _ => false };
            // Addresses into the program's own data and the stack differ between the two.
            let moved = |p: u64, q: u64| p == q || q == 0 && !gaps.is_empty() && e.is_code(p) || p > 0xfff && q > 0xfff && (e.mapped(p) && new.mapped(q) || a.on_stack(p) && b.on_stack(q) || b.import(q).is_some_and(|n| *n == format!("sub_{p:x}") || resolve(e, n).is_ok_and(|v| v.contains(&p))));
            // Where two pieces of memory differ. In the program's own data only what a run changed counts: the C knows no more than it uses.
            let own = x.mem.len() - kept.len(); let other = |i: usize| -> Option<usize> { let (p, q) = (&x.mem[i], &y.mem[i]); if p == q { return None }
                p.chunks(z).zip(q.chunks(z)).enumerate().find(|(k, (p, q))| { if p == q || alike && p.len() == z && moved(word(p, e.be), word(q, e.be)) { return false } if i < own { return true } let (a, b) = (&x.was[i - own][k * z..], &y.was[i - own][k * z..]); (if *k == 0 { kept[i - own].3 } else { 0 }..p.len()).any(|j| p[j] != q[j] && (p[j] != a[j] || q[j] != b[j])) }).map(|f| f.0 * z) };
            let apart = if ok(&y.stop) { (0..x.mem.len()).find_map(|i| other(i).map(|k| (i, k))) } else { None }; let same = ok(&y.stop) && apart.is_none() && x.out == y.out;
            if same && (x.ret == y.ret || nan || moved(x.ret, y.ret) || (f.start..f.end).contains(&x.ret)) { p.same += 1; if good.len() < 40 { good.push(case) } continue }
            // The C leaves out functions only reached through tables; running into one says nothing.
            if !ok(&y.stop) && !gaps.is_empty() { if why.is_empty() { why = "it calls a function the C leaves out".into() } continue }
            // A random number taken as an address may happen to lie in the program, where the original finds something and the C nothing.
            if alike {
                a.watch = Some(emu::Watch::default()); let _ = one(&mut a, f.entry(), narrow, e, &case, true)?; let w = a.watch.take().unwrap();
                let raw: HashSet<u64> = case.nodes.iter().chain(case.vals.iter().map(|v| &v.2)).flat_map(|b| b.chunks_exact(z)).map(|b| word(b, e.be)).chain(case.vals.iter().map(|v| v.1)).filter(|v| *v > 0xfff && *v < 1 << 28).collect();
                if raw.iter().any(|v| w.file.iter().any(|q| q.wrapping_sub(*v) < 4096) || matches!(y.stop, emu::Stop::Fault(_, q) if e.mapped(q) && q.wrapping_sub(*v) < 4096)) { p.outside += 1; continue }
                // An index past the end of a table reads whatever lies there, which the C cannot have. Reads that inputs with the same outcome make too are not that.
                if !good.is_empty() {
                    let mut far: HashSet<u64> = w.file; far.retain(|q| !shape.data.iter().any(|d| *q >= d.0 && *q - d.0 < d.1));
                    for c in &good { if far.is_empty() { break } a.watch = Some(emu::Watch::default()); let _ = one(&mut a, f.entry(), narrow, e, c, true)?; let w = a.watch.take().unwrap(); far.retain(|q| !w.file.contains(q)) }
                    if !far.is_empty() { p.outside += 1; continue }
                    // The same seen from the C: past the end of its own tables, and not in a text.
                    let mut size = vec![]; new.sizes(|v, n| size.push((v, n))); let letter = |q: u64| new.off(q).and_then(|o| new.data.get(o)).is_some_and(|c| (b' '..127).contains(c) || matches!(c, 9 | 10 | 13));
                    b.watch = Some(emu::Watch::default()); let _ = one(&mut b, g.entry(), new.arch.ptr() == 4, &new, &case, false)?; let mut far: HashSet<u64> = b.watch.take().unwrap().file; far.retain(|q| !size.iter().any(|d| *q >= d.0 && *q - d.0 < d.1) && !new.in_got(*q) && !letter(*q) && !letter(q.wrapping_sub(1)));
                    for c in &good { if far.is_empty() { break } b.watch = Some(emu::Watch::default()); let _ = one(&mut b, g.entry(), new.arch.ptr() == 4, &new, c, false)?; let w = b.watch.take().unwrap(); far.retain(|q| !w.file.contains(q)) }
                    if !far.is_empty() { p.outside += 1; continue }
                }
            }
            p.differ += 1; if p.different.is_some() { continue }
            // For work on the decompiler itself: where the two first write something different.
            if std::env::var_os("SQETCH_TRACE").is_some() {
                a.watch = Some(emu::Watch::default()); let _ = one(&mut a, f.entry(), narrow, e, &case, true)?; b.watch = Some(emu::Watch::default()); let _ = one(&mut b, g.entry(), new.arch.ptr() == 4, &new, &case, false)?;
                let (p, q) = (a.watch.take().unwrap().writes, b.watch.take().unwrap().writes); let k = (0..p.len().min(q.len())).find(|&i| (p[i].1, p[i].2) != (q[i].1, q[i].2)).unwrap_or(p.len().min(q.len()));
                let nm = |e: &Elf, q: u64| e.func_at(q).map_or(String::new(), |f| format!(" in {:#x} {}", f.start, names(e, std::iter::once(f.start)).get(&f.start).cloned().unwrap_or_default()));
                let (k, m) = if std::env::var("SQETCH_TRACE").is_ok_and(|v| v == "2") { (4, p.len().max(q.len())) } else { (k, k + 6) }; for i in k.saturating_sub(4)..m { for (w, e, v) in [("original", e, &p), ("C       ", &new, &q)] { if let Some(x) = v.get(i) { eprintln!("{w} {i} {:#x} writes {:#x} = {:#x}{} {}", x.0, x.1, x.2, nm(e, x.0), if w == "original" { a.import(x.0) } else { b.import(x.0) }.unwrap_or("")) } } }
                let _ = std::fs::copy(&so, "/tmp/trace.so"); let _ = std::fs::copy(&c, "/tmp/trace.c");
            }
            p.different = Some(format!("with {}, the original {}", case.vals.iter().map(|(k, v, b)| match k { 'p' if b.is_empty() => format!("linked data {}", v + 1), 'p' => format!("a buffer starting {}", b[..8].iter().map(|x| format!("{x:02x}")).collect::<String>()), 'd' => format!("{}", f64::from_bits(*v)), 'f' => format!("{}", f32::from_bits(*v as u32)), 'i' => format!("{}", *v as i32), _ => format!("{v}") }).collect::<Vec<_>>().join(", "), if !ok(&y.stop) { format!("returns but the C stops ({})", y.stop.text()) } else if x.out != y.out && apart.is_none() { format!("prints {:?} and the C {:?}", facts::clip(&String::from_utf8_lossy(&x.out), 60), facts::clip(&String::from_utf8_lossy(&y.out), 60)) } else if !same { let (i, k) = apart.unwrap_or((0, 0)); let (p, q) = (&x.mem[i], &y.mem[i]); let show = |b: &[u8]| b[k..(k + z).min(b.len())].iter().map(|x| format!("{x:02x}")).collect::<String>(); format!("leaves {} at {} and the C {}", show(p), if i >= own { format!("{:#x}", kept[i - own].0 + k as u64) } else { format!("byte {k} of piece {}", i + 1) }, show(q)) } else { format!("returns {:#x} and the C {:#x}", x.ret, y.ret) }));
        }
        if p.same == 0 && p.different.is_none() { p.note = Some(format!("{}", if p.outside > 0 { "every random input used a number as an address".to_string() } else { format!("random inputs never got through this function ({why})") })) }
        Ok(p)
    })();
    tick("run"); done(r)
}
pub fn show_text(e: &Elf, who: &str, limit: usize) -> Result<String, String> { show(e, who, limit).map(|x| x.0) }
pub fn find_func(e: &Elf, who: &str) -> Result<Func, String> { target(e, who) }
fn show(e: &Elf, who: &str, limit: usize) -> Result<(String, usize), String> {
    let f = target(e, who)?;
    let (imp, at) = e.imports();
    let t = facts::Text::new(e);
    let (mut want, mut labels, mut refs) = (vec![f.start], HashSet::default(), HashMap::default());
    let mut n = 0;
    isa::each(e, f, |i| {
        n += 1;
        if i.refs().is_empty() { return }
        refs.insert(i.ip, i.refs().to_vec());
        for &(a, k) in i.refs() { if a >= f.start && a < f.end { if k != Kind::Addr { labels.insert(a); } } else if e.func_at(a).is_some_and(|x| x.start == a) { want.push(a) } }
    });
    let nm = names(e, want.into_iter());
    let mut x = facts::one(e, &t, f, &mut vec![]);
    x.why.clear();
    if let Some(n) = nm.get(&f.start) { x.name = None; let _ = write!(x.why, "{n}"); }
    let mut o = x.line(f, imp).replace(", 0 callers)", ")").replacen("? note: ", "", 1) + "\n";
    for (ip, _, s) in isa::listing(e, f, limit) {
        let _ = write!(o, "{} {ip:x}  {s}", if labels.contains(&ip) { ">" } else { " " });
        for &(a, k) in refs.get(&ip).into_iter().flatten() {
            let c = if let Some(&m) = at.get(&a) { Some(facts::demangle(&imp[m as usize])) }
                else if let Some(n) = nm.get(&a) { Some(n.clone()) }
                else if k != Kind::Addr { None }
                else if let Some(s) = t.c(a) { Some(js(facts::clip(&s, 100).as_bytes())) }
                else { t.pair(a).map(|(s, l)| l.map_or_else(|| js(facts::clip(s, 100).as_bytes()), |l| format!("{s}:{l}"))) };
            match c { Some(c) => { let _ = write!(o, "  ; {c}"); } None if k == Kind::Addr && !e.arch.x86() => { let _ = write!(o, "  ; {a:#x}"); } None => {} }
        }
        o.push('\n');
    }
    if n > limit { let _ = writeln!(o, "… {} more instructions; raise --limit to see them", n - limit); }
    Ok((o, n))
}

#[derive(Default)]
pub struct Opt { /** Do it without asking. */ pub yes: bool, /** Bare code: processor and address. */ pub raw: Option<String>, pub json: bool, pub limit: Option<usize>, pub seed: Option<u64>, pub tol: f64, pub lang: Option<String>, pub model: Option<String>, pub run: Vec<String>, pub rounds: Option<usize>, pub out: Option<String>, /** With everything the function calls. */ pub deep: bool, /** Compile the C and compare it with the original. */ pub check: bool }
/// A command line as the user's own shell would run it, so quotes and pipes work.
pub fn shell(c: &str) -> Vec<String> { if cfg!(windows) { vec!["cmd".into(), "/C".into(), c.into()] } else { vec!["sh".into(), "-c".into(), c.into()] } }
/// Open a program, or with `--raw arm:0x8000` bare code that says nothing about itself.
pub fn open(path: &str, opt: &Opt) -> Result<Elf, String> {
    use elf::Arch::*; let Some(w) = &opt.raw else { return Elf::open(path) }; let (k, base) = w.split_once(':').unwrap_or((w, "0")); let base = u64::from_str_radix(base.trim_start_matches("0x"), 16).ok().ok_or("--raw takes a processor and, if known, the address the code is loaded at: --raw arm:0x8000")?;
    let (arch, be) = match k { "x64" | "x86-64" => (X64, false), "x86" => (X86, false), "arm64" => (Arm64, false), "arm" | "thumb" => (Arm, false), "mips" => (Mips, true), "mipsel" => (Mips, false), "ppc" => (Ppc, true), "ppc64" => (Ppc64, true), "ppc64le" => (Ppc64, false), "riscv32" => (Riscv32, false), "riscv64" => (Riscv64, false), _ => return Err("--raw knows x64, x86, arm, thumb, arm64, mips, mipsel, ppc, ppc64, ppc64le, riscv32, riscv64".into()) };
    Elf::raw(elf::Data::open(path)?, arch, base, vec![base + (k == "thumb") as u64], be)
}
/// Every command, for both the terminal and MCP. Also records how long it took.
pub fn exec(cmd: &str, a: &[&str], opt: &Opt) -> Result<String, String> {
    let t = std::time::Instant::now();
    let mut bytes = 0;
    let mut unknown = None;
    let r = (|| -> Result<(String, usize), String> {
        let arg = |i: usize| a.get(i).copied().ok_or_else(|| format!("{cmd}: missing argument\n\n{HELP}"));
        if cmd == "stats" { return Ok((know::stats(), 0)) }
        if cmd == "model" { return Ok((weights::open(arg(0)?)?.report(arg(0)?), 1)) }
        if cmd == "model-diff" { return Ok((weights::diff(arg(0)?, arg(1)?)?, 1)) }
        if cmd == "publish" {
            let p = publish::plan(arg(0)?, a.get(1).copied())?; let mut o = p.text(); if !opt.yes { use std::io::IsTerminal; if !std::io::stdin().is_terminal() { return Ok((o + "Nothing was sent. Add --yes to put it online.\n", 0)) } print!("{o}Put it online? [y/N] "); let _ = std::io::stdout().flush(); let mut l = String::new(); let _ = std::io::stdin().read_line(&mut l); if !matches!(l.trim(), "y" | "Y" | "yes") { return Ok(("Nothing was sent.\n".into(), 0)) } o.clear() }
            return publish::run(&p, &mut |l| println!("{l}")).map(|t| (o + &t, 1));
        }
        if cmd == "site" {
            let u = arg(0)?; if let Some(f) = a.get(1) { let s = site::inspect(u)?; let x = s.assets.iter().find(|x| x.url == *f).or_else(|| s.assets.iter().find(|x| x.url.contains(*f))).ok_or_else(|| format!("no file called {f}; ere site {u} lists them"))?; let t = site::pretty(&x.body, x.kind == "script"); return Ok((t.lines().take(opt.limit.unwrap_or(400)).collect::<Vec<_>>().join("\n") + "\n", 1)) }
            let s = site::inspect(u)?; return Ok((if opt.json { s.json().to_string() + "\n" } else { s.report(opt.limit.unwrap_or(40)) }, s.built.len()));
        }
        if matches!(cmd, "identify" | "unpack") {
            let d = elf::Data::open(arg(0)?)?; if d.is_empty() { return Err(format!("{}: empty file", a[0])) } bytes = d.len() as u64;
            let p = what::file(&d, a[0]);
            if cmd == "unpack" { let v = p.unpack(&d, std::path::Path::new(arg(1)?))?; let mut o = format!("{} files written to {}\n", v.len(), a[1]); for (n, l) in v.iter().take(opt.limit.unwrap_or(40)) { let _ = writeln!(o, "  {n}  ({})", what::size(*l)); } if v.len() > opt.limit.unwrap_or(40) { let _ = writeln!(o, "  …"); } return Ok((o, v.len())) }
            let n = p.count(); return Ok((if opt.json { let mut o = String::new(); p.json(&mut o); o + "\n" } else { p.show(opt.limit.unwrap_or(120)) }, n));
        }
        // Bytecode has its own reader for the same questions.
        if let Ok(d) = elf::Data::open(arg(0)?) && d.len() > 7 && code::is(&d) && let Some(p) = code::open(&d) {
            bytes = d.len() as u64; let p = p?; let lim = |n: usize| opt.limit.unwrap_or(n);
            return Ok(match cmd {
                "report" | "identify" => (p.report(arg(0)?, lim(15)), p.funcs.len()), "find" => p.find(arg(1)?, lim(40)), "callers" => p.callers(arg(1)?, lim(60)), "show" | "decompile" => (p.show(arg(1)?, lim(600))?, 1),
                "functions" => { let v: Vec<&code::CFn> = p.funcs.iter().take(opt.limit.unwrap_or(if opt.json { usize::MAX } else { 60 })).collect(); (if opt.json { format!("{{\"functions\":[{}]}}\n", v.iter().map(|f| format!("{{\"address\":\"{:#x}\",\"size\":{},\"callers\":0,\"calls\":{},\"level\":\"named\",\"from\":\"the file\",\"name\":{}}}", f.at, f.size, f.calls.len(), js(f.name.as_bytes()))).collect::<Vec<_>>().join(",")) } else { v.iter().map(|f| format!("{:#x} {} ({} bytes)\n", f.at, f.name, f.size)).collect() }, p.funcs.len()) }
                _ => return Err(format!("{cmd} works on machine code; this is {}. Try report, functions, find, callers or show.", p.kind)),
            });
        }
        tick("start");
        let e = open(arg(0)?, opt)?;
        tick("opened");
        bytes = e.data.len() as u64;
        let lim = |d: usize| opt.limit.unwrap_or(d);
        let mut o = String::new();
        Ok(match cmd {
            "find" => {
                let v = find(&e, arg(1)?);
                let all: Vec<&Ref> = v.iter().flat_map(|f| &f.refs).collect();
                let ps = parents(&e, &all);
                tick("pieces joined");
                if opt.json { for f in v.iter().take(opt.limit.unwrap_or(usize::MAX)) { let _ = write!(o, "{{\"address\":\"{:#x}\",\"text\":{},\"refs\":[", f.address, js(f.text.as_bytes())); json_refs(&f.refs, &ps, &mut o); o.push_str("]}\n") } }
                else {
                    let n = lim(40);
                    // Strings some code uses come first; unused ones are often symbol names.
                    let (used, idle): (Vec<_>, Vec<_>) = v.iter().partition(|f| !f.refs.is_empty());
                    let nm = names(&e, used.iter().take(n).flat_map(|f| &f.refs).map(|r| *ps.get(&r.func).unwrap_or(&r.func)));
                    let _ = writeln!(o, "{} string{}, {} used directly by code", v.len(), if v.len() == 1 { "" } else { "s" }, used.len());
                    for f in used.iter().chain(&idle).take(n) { let _ = writeln!(o, "{:#x} {}", f.address, js(facts::clip(&f.text, 160).as_bytes())); text_refs(&f.refs.iter().collect::<Vec<_>>(), &ps, &nm, 8, "    ", &mut o) }
                    if v.len() > n { let _ = writeln!(o, "… {} more strings", v.len() - n); }
                }
                (o, v.len())
            }
            "callers" => {
                let v = callers(&e, arg(1)?)?;
                let all: Vec<&Ref> = v.iter().collect();
                let ps = parents(&e, &all);
                if opt.json { let _ = write!(o, "{{\"target\":{},\"refs\":[", js(arg(1)?.as_bytes())); json_refs(&v, &ps, &mut o); o.push_str("]}\n") }
                else {
                    let mut all = all;
                    all.sort_by_key(|r| (*ps.get(&r.func).unwrap_or(&r.func), r.site));
                    let mut fs: Vec<u64> = all.iter().filter(|r| r.func != 0).map(|r| *ps.get(&r.func).unwrap_or(&r.func)).collect();
                    fs.dedup();
                    let nm = names(&e, fs.iter().take(lim(100)).copied());
                    let _ = writeln!(o, "{} references from {} functions", v.len(), fs.len());
                    text_refs(&all, &ps, &nm, lim(100), "  ", &mut o);
                }
                (o, v.len())
            }
            "show" => show(&e, arg(1)?, lim(400))?,
            "functions" => functions(&e, opt),
            "decompile" => { let f = target(&e, arg(1)?)?; let c = decompile(&e, f, opt.deep)?; (if opt.check { format!("// {}\n{c}", prove(&e, f, 200, opt.seed.unwrap_or(1))?.text()) } else { c }, 1) }
            "cases" => {
                let sig = spec::Sig::parse(arg(2)?)?;
                let f = target(&e, arg(1)?)?;
                let sp = spec::make(&e, f, sig.clone(), lim(500), opt.seed.unwrap_or(1), std::time::Duration::from_secs(8))?;
                o.push_str(&sp.summary());
                if sp.cases.is_empty() { return Err(format!("{o}no usable cases: check the signature\n\n{}", spec::SIGNATURE_HELP)) }
                let _ = write!(o, "\n{}\nExamples, input then expected output:\n", sig.protocol());
                for c in sp.cases.iter().take(if opt.json { usize::MAX } else { 12 }) { let _ = writeln!(o, "{}\n  -> {}", if opt.json { spec::line(&sig, c) } else { spec::readable(&sig, c) }, c.want.iter().map(|w| if opt.json { w.show() } else { facts::clip(&w.show(), 200) }).collect::<Vec<_>>().join("\t")); }
                let n = sp.cases.len();
                (o, n)
            }
            "rewrite" => {
                let sig = spec::Sig::parse(arg(2)?)?;
                let model = opt.model.as_deref().filter(|m| !m.trim().is_empty()).ok_or("rewrite needs a model, after --model: a command that reads a prompt and prints code, or a service such as https://api.openai.com/v1#NAME with its key in SQETCH_API_KEY. An agent that writes the code itself should use cases and verify instead")?;
                let d = drive::rewrite(&e, arg(1)?, sig, opt.lang.as_deref(), model, opt.rounds.unwrap_or(5), opt.seed.unwrap_or(1), opt.out.as_deref().unwrap_or("ere-out"), opt.tol)?;
                let _ = write!(o, "{}", d.log);
                if d.passed { let _ = write!(o, "\nVerified: the {} rewrite matches the original on every test, after {} round{}.\nSaved to {}\n", d.lang, d.rounds, if d.rounds == 1 { "" } else { "s" }, d.path.display()); }
                else { let _ = write!(o, "\nNot verified after {} rounds. The latest attempt is saved to {} for you to look at.\n", d.rounds, d.path.display()); return Err(o); }
                (o, d.rounds)
            }
            "verify" => {
                let sig = spec::Sig::parse(arg(2)?)?;
                let f = target(&e, arg(1)?)?;
                if opt.run.is_empty() { return Err("verify needs the command that runs your rewrite".into()) }
                // A new seed each time, so a rewrite cannot be fitted to cases it has already seen.
                let seed = opt.seed.unwrap_or_else(|| std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.as_nanos() as u64 % 1_000_000));
                let sp = spec::make(&e, f, sig.clone(), lim(2000), seed, std::time::Duration::from_secs(8))?;
                if sp.cases.is_empty() { return Err(format!("{}no usable cases: check the signature\n\n{}", sp.summary(), spec::SIGNATURE_HELP)) }
                let v = spec::judge(&sig, &sp, std::process::Command::new(&opt.run[0]).args(&opt.run[1..]), opt.tol, std::time::Duration::from_secs(120))?;
                let _ = write!(o, "{}\n{}", v.text(&sig, &sp, 5), sp.summary());
                let _ = writeln!(o, "seed {seed} (repeat this exact test with --seed {seed})");
                if !v.failed.is_empty() { return Err(o) }
                (o, v.total)
            }
            "report" => { let (s, u) = facts::report(&e, arg(0)?, lim(15)); unknown = Some(u); (s, e.funcs().len()) }
            "diff" => print::diff(&e, &Elf::open(arg(1)?)?, lim(40))?,
            "learn" => {
                let mut n = 0;
                for p in a { let r = Elf::open(p).and_then(|e| facts::learn(&e)); match r { Ok((s, new)) => { n += new; let _ = writeln!(o, "{p}: {s} named functions, {new} new"); } Err(m) if a.len() > 1 => { let _ = writeln!(o, "{p}: skipped, {m}"); } Err(m) => return Err(m) } }
                (o, n)
            }
            "note" => {
                let f = target(&e, arg(1)?)?;
                let p = print::print(&e, f, &mut vec![]).ok_or("function lies outside the file")?;
                know::note(&e, f, p, arg(2)?, a.get(3).copied().unwrap_or(""))?;
                (format!("recorded {:#x} as {}{}\n", f.start, arg(2)?, if f.end - f.start < know::MIN_BYTES { " (too small to recognise in other builds, so this applies to this file only)" } else { "" }), 1)
            }
            "selftest" => { print::selftest(&e, &mut o); o += &facts::audit(&e); (o, 0) }
            _ => return Err(HELP.into()),
        })
    })();
    if !matches!(cmd, "stats" | "selftest") {
        // Log the reason without the path it was about.
        let reason = r.as_ref().err().map(|m| if m.starts_with("FAIL") { "rewrite did not match" } else { m }).map(|m| m.lines().next().unwrap_or("").replace(a.first().copied().unwrap_or("\0"), "<file>")).map(|m| if m.starts_with("no function or import") { "name not found".into() } else { facts::clip(&m, 120) });
        know::log(cmd, bytes, t.elapsed().as_secs_f64() * 1e3, r.as_ref().map_or(0, |x| x.1), reason.as_deref(), unknown);
    }
    tick("done");
    r.map(|x| x.0)
}

fn main() {
    let mut a: Vec<String> = std::env::args().skip(1).collect();
    let mut opt = Opt::default();
    // Everything after -- belongs to the program being tested.
    let tail = a.iter().position(|x| x == "--").map(|i| { let t = a.split_off(i + 1); a.pop(); t }).unwrap_or_default();
    if let Some(i) = a.iter().position(|x| x == "--check") { a.remove(i); opt.check = true }
    if let Some(i) = a.iter().position(|x| x == "--yes") { a.remove(i); opt.yes = true }
    if let Some(i) = a.iter().position(|x| x == "--deep") { a.remove(i); opt.deep = true }
    if let Some(i) = a.iter().position(|x| x == "--json") { a.remove(i); opt.json = true }
    let mut take = |k: &str| a.iter().position(|x| x == k).and_then(|i| { let v = a.get(i + 1).cloned(); a.drain(i..(i + 2).min(a.len())); v });
    opt.limit = take("--limit").or_else(|| take("-n")).and_then(|n| n.parse().ok());
    opt.seed = take("--seed").and_then(|n| n.parse().ok());
    opt.tol = take("--tolerance").and_then(|n| n.parse().ok()).unwrap_or(0.0);
    opt.lang = take("--lang");
    opt.rounds = take("--rounds").and_then(|n| n.parse().ok());
    opt.out = take("--out");
    opt.model = take("--model"); opt.raw = take("--raw");
    opt.run = tail;
    let r = match a.first().cloned().as_deref() {
        Some("mcp") => return mcp::serve(),
        Some("gui") => { let quiet = a.iter().position(|x| x == "--no-window").map(|i| a.remove(i)).is_some(); gui::serve(a.get(1).map(|s| s.as_str()), !quiet).map(|_| String::new()) }
        Some("vectest") => Ok(cgen::vector_test()),
        Some("raw") if a.len() == 3 => raw(&a[1], &a[2]).map(|_| String::new()),
        Some("--version" | "-V") => Ok(format!("ere {}\n", env!("CARGO_PKG_VERSION"))),
        Some("--help" | "-h" | "help") | None => Ok(format!("{HELP}\n")),
        Some(c) => exec(c, &a[1..].iter().map(|s| s.as_str()).collect::<Vec<_>>(), &opt),
    };
    match r { Ok(o) => { let _ = std::io::stdout().write_all(o.as_bytes()); } Err(m) => { eprintln!("{m}"); std::process::exit(1) } }
}

/// Hidden: `ere raw FILE FN hexargs...` runs one call from a batch on stdin, for grading against a real CPU.
/// Each line: comma-separated arguments; an integer, or b:HEX for a buffer. Prints the result and every buffer.
fn raw(file: &str, who: &str) -> Result<(), String> {
    let e = Elf::open(file)?;
    let f = target(&e, who)?;
    let im = emu::Image::new(&e)?;
    let mut m = emu::Emu::new(&im);
    m.limit = 50_000_000;
    let mut o = String::new();
    for l in std::io::stdin().lines().map_while(Result::ok) {
        m.reset(0);
        let mut bufs = vec![];
        let mut args = vec![];
        for a in l.split(',').filter(|a| !a.is_empty()) {
            let h = |h: &str| u64::from_str_radix(h, 16).unwrap();
            if let Some(h) = a.strip_prefix("b:") {
                let b: Vec<u8> = (0..h.len() / 2).map(|i| u8::from_str_radix(&h[i * 2..i * 2 + 2], 16).unwrap()).collect();
                let p = m.put(&b).map_err(|s| s.text())?;
                bufs.push((p, b.len() as u64));
                args.push(emu::Av::Int(p));
            } else if let Some(x) = a.strip_prefix("d:") { args.push(emu::Av::D(h(x))) } else if let Some(x) = a.strip_prefix("f:") { args.push(emu::Av::F(h(x))) }
            else if let Some(x) = a.strip_prefix("w:") { args.push(emu::Av::Wide(h(x))) }
            else { args.push(emu::Av::Int(a.parse::<i128>().map_err(|x| x.to_string())? as u64)) }
        }
        let s = m.call(f.entry(), &args);
        if s == emu::Stop::Returned {
            let _ = write!(o, "{:x} {:x}", m.result(true), m.float_result(true));
            for (p, n) in bufs { let b = m.bytes(p, n).map_err(|s| s.text())?; o.push(' '); for x in b { let _ = write!(o, "{x:02x}"); } }
        } else { o.push_str("! "); o.push_str(&s.text()) }
        o.push('\n');
    }
    print!("{o}");
    Ok(())
}
