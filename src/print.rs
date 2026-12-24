//! Function fingerprints that survive relinking: the bytes of a function with every
//! position-dependent field zeroed. Same fingerprint = same machine code, wherever it moved.
use crate::{elf::{Arch, Elf, Func}, isa::{self, Flow, Ins}, scan};
use std::{fmt::Write as _};
use crate::fast::{HashMap};

#[inline]
fn mix(h: u128, w: u64) -> u128 { (h ^ w as u128).wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b).rotate_left(47) }
pub fn hash(b: &[u8]) -> u128 {
    let mut h = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58du128 ^ b.len() as u128;
    for w in b.chunks(8) { let mut x = [0; 8]; x[..w.len()].copy_from_slice(w); h = mix(h, u64::from_le_bytes(x)) }
    mix(h, 0)
}
pub fn print(e: &Elf, f: Func, buf: &mut Vec<u8>) -> Option<u128> { walk(e, f, buf, |_| {}) }

/// Decode a function once: hand each instruction to `each`, return the fingerprint.
pub fn walk(e: &Elf, f: Func, buf: &mut Vec<u8>, mut each: impl FnMut(&Ins)) -> Option<u128> {
    let b = e.slice(f.start, f.end)?;
    buf.clear();
    buf.extend_from_slice(b);
    isa::each(e, f, |i| {
        each(i);
        let at = (i.ip - f.start) as usize;
        let near = matches!(i.flow, Flow::Call | Flow::Jump | Flow::Branch) && i.refs().first().is_some_and(|r| r.0 >= f.start && r.0 < f.end);
        if near { return }
        for (o, n) in i.zx { let (a, z) = (at + o as usize, (at + o as usize + n as usize).min(buf.len())); if a < z { buf[a..z].fill(0) } }
        if i.zap != 0 && (i.zap_always || !i.refs().is_empty()) && at + i.len as usize <= buf.len() {
            let z = if e.be { i.zap.to_be_bytes() } else { i.zap.to_le_bytes() };
            for (x, m) in buf[at..at + i.len as usize].iter_mut().zip(z) { *x &= !m }
        }
    });
    // Different processors never share a fingerprint. x86-64 keeps the plain hash, so names learned by 0.1 still apply.
    Some(if e.arch == Arch::X64 { hash(buf) } else { mix(hash(buf), e.arch as u64 + 1) })
}
pub fn all(e: &Elf) -> Vec<(Func, u128)> {
    let fs = e.funcs();
    let mut v: Vec<(Func, u128)> = scan::share(fs.len(), 256, |r, (v, buf): &mut (Vec<(Func, u128)>, Vec<u8>)| for f in &fs[r] { if let Some(h) = print(e, *f, buf) { v.push((*f, h)) } }).into_iter().flat_map(|x| x.0).collect();
    v.sort_unstable_by_key(|x| x.0.start);
    v
}

pub struct Diff { pub before: usize, pub after: usize, pub same_bytes: u64, pub bytes: u64, pub gone: usize, pub new: Vec<Func> }
pub fn compare(a: &Elf, b: &Elf) -> Result<Diff, String> {
    if a.arch != b.arch { return Err(format!("these are for different processors ({} and {}), so their code cannot be compared", a.arch.name(), b.arch.name())) }
    let (fa, fb) = (all(a), all(b));
    let mut m: HashMap<u128, u32> = HashMap::with_capacity_and_hasher(fa.len(), Default::default());
    for x in &fa { *m.entry(x.1).or_default() += 1 }
    let mut d = Diff { before: fa.len(), after: fb.len(), same_bytes: 0, bytes: 0, gone: 0, new: vec![] };
    for (f, h) in &fb { let l = f.end - f.start; d.bytes += l; match m.get_mut(h) { Some(n) if *n > 0 => { *n -= 1; d.same_bytes += l } _ => d.new.push(*f) } }
    d.gone = m.values().map(|x| *x as usize).sum();
    d.new.sort_by_key(|f| std::cmp::Reverse(f.end - f.start));
    Ok(d)
}
pub fn diff(a: &Elf, b: &Elf, limit: usize) -> Result<(String, usize), String> {
    let d = compare(a, b)?;
    let mut o = format!("{} functions before, {} after\nunchanged: {} ({:.1}% of the new code)\nchanged or new: {}\nchanged or removed: {}\n", d.before, d.after, d.after - d.new.len(), 100.0 * d.same_bytes as f64 / d.bytes.max(1) as f64, d.new.len(), d.gone);
    if !d.new.is_empty() {
        let t = crate::facts::Text::new(b);
        let mut buf = vec![];
        let mut names = crate::names(b, d.new.iter().take(limit).map(|f| f.start));
        for f in d.new.iter().take(limit) {
            let mut x = crate::facts::one(b, &t, *f, &mut buf);
            x.why.clear();
            if let Some(n) = names.remove(&f.start) { x.name = Some((n, crate::facts::Src::Symbol)) }
            let l = x.line(*f, &b.imports().0);
            let _ = writeln!(o, "  {}", l.replace(", 0 callers)", ")"));
        }
        if d.new.len() > limit { let _ = writeln!(o, "  … {} more", d.new.len() - limit); }
    }
    Ok((o, d.new.len()))
}

/// Compare the x86-64 length table with a full decoder on every instruction of every function.
pub fn selftest(e: &Elf, o: &mut String) {
    use iced_x86::{Decoder, DecoderOptions};
    let (mut n, mut unknown, mut wrong) = (0u64, 0u64, 0u64);
    for f in e.funcs() {
        let Some(b) = e.slice(f.start, f.end) else { continue };
        if e.arch != Arch::X64 { isa::each(e, *f, |_| n += 1); continue }
        for i in Decoder::with_ip(64, b, f.start, DecoderOptions::NONE) {
            if i.is_invalid() { continue }
            n += 1;
            match crate::len::len(&b[(i.ip() - f.start) as usize..]) { None => unknown += 1, Some(l) if l != i.len() => { wrong += 1; if wrong <= 5 { let _ = writeln!(o, "{:#x} table {l} decoder {}", i.ip(), i.len()); } } _ => {} }
        }
    }
    let _ = writeln!(o, "{{\"instructions\":{n},\"wrong_length\":{wrong},\"left_to_full_decoder\":{unknown}}}");
}
