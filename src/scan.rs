//! The fast path. On x86 a reference is a 4-byte field: relative to the next instruction, or an
//! address. So test *every* byte offset of the code as if a field started there, sixteen at a time,
//! and decode only functions that hit. Other processors build addresses in steps, so their code is
//! decoded in full, one function per task.
use crate::{elf::{Arch, Elf, Func}, isa::{self, Flow}};
use iced_x86::{Decoder, DecoderOptions};
use std::{sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed}};
use crate::fast::{HashMap};

/// `func` is 0 for a match in code that belongs to no known function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Ref { pub target: u64, pub site: u64, pub func: u64, pub fend: u64, pub kind: Kind }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind { Call, Jump, Branch, Addr }

pub fn threads() -> usize { std::thread::available_parallelism().map_or(1, |n| n.get()) }
/// Share `n` numbered jobs between all cores, `step` at a time.
pub fn share<T: Send + Default>(n: usize, step: usize, f: impl Fn(std::ops::Range<usize>, &mut T) + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let work = || { let mut t = T::default(); loop { let a = next.fetch_add(step, Relaxed); if a >= n { return t } f(a..(a + step).min(n), &mut t) } };
    if n <= step { return vec![work()] }
    std::thread::scope(|s| { let h: Vec<_> = (1..threads()).map(|_| s.spawn(&work)).collect(); let mut v = vec![work()]; for x in h { v.push(x.join().unwrap()) } v })
}

type Win = (u64, u32); // (low address, size)

#[cfg(target_arch = "x86_64")]
macro_rules! by_shape {
    ($f:ident, $w:ident, $a:ident, $from:ident, $x:tt) => { by_shape!(@ $f, $w, $a, $from, $x, 1 0, 2 0, 3 0, 4 0, 1 1, 2 2, 3 3, 4 4, 1 2, 2 4, 3 6, 4 8) };
    (@ $f:ident, $w:ident, $a:ident, $from:ident, $x:tt, $($n:literal $m:literal),*) => { match ($w.len(), $a.len()) { $(($n, $m) => by_shape!(! $f, $n, $m, $w, $a, $x),)* _ => $from } };
    (! $f:ident, $n:literal, $m:literal, $w:ident, $a:ident, ($($x:expr),*)) => { unsafe { $f::<$n, $m>($($x,)* $w[..].try_into().unwrap(), $a[..].try_into().unwrap()) } };
}

/// Offsets in `code` whose 4-byte field may point into a window. May over-report, never under-report.
/// 32-bit arithmetic is enough: anything it lets through by wrapping is rejected later in 64 bits.
fn filter(code: &[u8], va: u64, from: usize, to: usize, win: &[Win], abs: &[u32], out: &mut Vec<u32>) {
    let mut from = from;
    let (w, a) = flat(win, abs);
    // SAFETY: the feature was just detected; the functions bound their own loads.
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("avx512f") { from = by_shape!(filter_avx512, w, a, from, (code, va, from, to, out)) }
    else if is_x86_feature_detected!("avx2") { from = by_shape!(filter_avx2, w, a, from, (code, va, from, to, out)) }
    let base = va.wrapping_add(4) as u32;
    for i in from..to.min(code.len().saturating_sub(3)) {
        let v = u32::from_le_bytes(code[i..i + 4].try_into().unwrap());
        let t = v.wrapping_add(base).wrapping_add(i as u32);
        if w.iter().any(|w| t.wrapping_sub(w.0) < w.1) || a.iter().any(|w| v.wrapping_sub(w.0) < w.1) { out.push(i as u32) }
    }
}
/// `win` and `abs` flattened to (low, size) pairs, so the loops below have a fixed shape: `W` windows for
/// the field read as relative to the next instruction, `A` for the field read as an address.
fn flat(win: &[Win], abs: &[u32]) -> (Vec<(u32, u32)>, Vec<(u32, u32)>) {
    (win.iter().map(|w| (w.0 as u32, w.1)).collect(), abs.iter().flat_map(|b| win.iter().map(move |w| ((w.0 as u32).wrapping_sub(*b), w.1))).collect())
}
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn filter_avx2<const W: usize, const A: usize>(code: &[u8], va: u64, from: usize, to: usize, out: &mut Vec<u32>, win: &[(u32, u32); W], abs: &[(u32, u32); A]) -> usize {
    use std::arch::x86_64::*;
    let w = win.map(|w| (_mm256_set1_epi32(w.0 as i32), _mm256_set1_epi32((w.1 - 1) as i32)));
    let a = abs.map(|w| (_mm256_set1_epi32(w.0 as i32), _mm256_set1_epi32((w.1 - 1) as i32)));
    let mut pos = _mm256_add_epi32(_mm256_set1_epi32((va as u32).wrapping_add(4 + from as u32) as i32), _mm256_setr_epi32(0, 4, 8, 12, 16, 20, 24, 28));
    let (one, next) = (_mm256_set1_epi32(1), _mm256_set1_epi32(29));
    let mut i = from;
    while i + 32 <= to && i + 35 <= code.len() {
        for k in 0..4usize {
            // SAFETY: i + k + 32 <= code.len() by the loop condition.
            let v = unsafe { _mm256_loadu_si256(code.as_ptr().add(i + k).cast()) };
            let t = _mm256_add_epi32(v, pos);
            let mut m = _mm256_setzero_si256();
            for n in 0..W { let x = _mm256_sub_epi32(t, w[n].0); m = _mm256_or_si256(m, _mm256_cmpeq_epi32(_mm256_min_epu32(x, w[n].1), x)) }
            for n in 0..A { let x = _mm256_sub_epi32(v, a[n].0); m = _mm256_or_si256(m, _mm256_cmpeq_epi32(_mm256_min_epu32(x, a[n].1), x)) }
            let mut b = _mm256_movemask_ps(_mm256_castsi256_ps(m)) as u32;
            while b != 0 { out.push((i + k) as u32 + 4 * b.trailing_zeros()); b &= b - 1 }
            pos = _mm256_add_epi32(pos, if k < 3 { one } else { next });
        }
        i += 32;
    }
    i
}
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn filter_avx512<const W: usize, const A: usize>(code: &[u8], va: u64, from: usize, to: usize, out: &mut Vec<u32>, win: &[(u32, u32); W], abs: &[(u32, u32); A]) -> usize {
    use std::arch::x86_64::*;
    let w = win.map(|w| (_mm512_set1_epi32(w.0 as i32), _mm512_set1_epi32(w.1 as i32)));
    let a = abs.map(|w| (_mm512_set1_epi32(w.0 as i32), _mm512_set1_epi32(w.1 as i32)));
    let mut pos = _mm512_add_epi32(_mm512_set1_epi32((va as u32).wrapping_add(4 + from as u32) as i32), _mm512_setr_epi32(0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60));
    let (one, next) = (_mm512_set1_epi32(1), _mm512_set1_epi32(61));
    let mut i = from;
    while i + 64 <= to && i + 67 <= code.len() {
        for k in 0..4usize {
            // SAFETY: i + k + 64 <= code.len() by the loop condition.
            let v = unsafe { _mm512_loadu_si512(code.as_ptr().add(i + k).cast()) };
            let t = _mm512_add_epi32(v, pos);
            let mut b = 0u16;
            for n in 0..W { b |= _mm512_cmplt_epu32_mask(_mm512_sub_epi32(t, w[n].0), w[n].1) }
            for n in 0..A { b |= _mm512_cmplt_epu32_mask(_mm512_sub_epi32(v, a[n].0), a[n].1) }
            while b != 0 { out.push((i + k) as u32 + 4 * b.trailing_zeros()); b &= b - 1 }
            pos = _mm512_add_epi32(pos, if k < 3 { one } else { next });
        }
        i += 64;
    }
    i
}

/// Offsets of the rel32 field of everything shaped like a near call, jump or conditional jump.
fn branches(code: &[u8], from: usize, to: usize, out: &mut Vec<u32>) {
    let mut from = from;
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2 was just detected; the function bounds its own loads.
        from = unsafe { branches_avx2(code, from, to, out) };
    }
    for i in from..to.min(code.len().saturating_sub(5)) {
        if code[i] & 0xfe == 0xe8 { out.push(i as u32 + 1) } else if code[i] == 0x0f && code[i + 1] & 0xf0 == 0x80 { out.push(i as u32 + 2) }
    }
}
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn branches_avx2(code: &[u8], from: usize, to: usize, out: &mut Vec<u32>) -> usize {
    use std::arch::x86_64::*;
    let s = |x: u8| _mm256_set1_epi8(x as i8);
    let mut i = from;
    while i + 32 <= to && i + 38 <= code.len() {
        // SAFETY: i + 33 <= code.len() by the loop condition.
        let (v, n) = unsafe { (_mm256_loadu_si256(code.as_ptr().add(i).cast()), _mm256_loadu_si256(code.as_ptr().add(i + 1).cast())) };
        let one = _mm256_cmpeq_epi8(_mm256_and_si256(v, s(0xfe)), s(0xe8));
        let two = _mm256_and_si256(_mm256_cmpeq_epi8(v, s(0x0f)), _mm256_cmpeq_epi8(_mm256_and_si256(n, s(0xf0)), s(0x80)));
        let two = _mm256_movemask_epi8(two) as u32;
        let mut b = _mm256_movemask_epi8(one) as u32 | two;
        while b != 0 { let k = b.trailing_zeros(); out.push(i as u32 + k + 1 + (two >> k & 1)); b &= b - 1 }
        i += 32;
    }
    i
}

/// Split sorted ranges where they are far apart, so the filter can use tight windows.
fn windows(r: &[(u64, u64)]) -> Vec<(u64, u32)> {
    let mut w: Vec<(u64, u64)> = vec![];
    for x in r { match w.last_mut() { Some(l) if x.0 - l.1.min(x.0) < 1 << 18 => l.1 = l.1.max(x.1), _ => w.push(*x) } }
    while w.len() > 4 {
        let i = (1..w.len()).min_by_key(|&i| w[i].0 - w[i - 1].1).unwrap();
        w[i - 1].1 = w[i].1;
        w.remove(i);
    }
    // A field may be followed by an immediate of up to 4 bytes, which shifts the target up.
    w.iter().map(|x| { let lo = x.0.saturating_sub(4); (lo, (x.1 - lo).min(u32::MAX as u64) as u32) }).collect()
}

/// A coarse map of the wanted addresses: one lookup rejects almost every filter hit.
struct Coarse { lo: u64, bits: Vec<u64> }
impl Coarse {
    fn new(r: &[(u64, u64)]) -> Coarse {
        let lo = r[0].0.saturating_sub(4) >> 6;
        let hi = r[r.len() - 1].1 >> 6;
        let mut bits = vec![0u64; if hi - lo < 1 << 25 { (hi - lo) as usize / 64 + 1 } else { 0 }];
        if !bits.is_empty() { for x in r { for k in x.0.saturating_sub(4) >> 6..=(x.1 - 1) >> 6 { bits[((k - lo) / 64) as usize] |= 1 << ((k - lo) & 63) } } }
        Coarse { lo, bits }
    }
    #[inline(always)]
    fn may(&self, t: u64) -> bool {
        if self.bits.is_empty() { return true }
        let k = (t >> 6).wrapping_sub(self.lo);
        self.bits.get((k / 64) as usize).is_some_and(|w| w >> (k & 63) & 1 != 0)
    }
}

fn inside(r: &[(u64, u64)], t: u64) -> bool { let i = r.partition_point(|x| x.0 <= t); i > 0 && t < r[i - 1].1 }

/// Run `f(segment va, code, field offsets)` over all code, in parallel, with the fields `pick` selects.
fn sweep<T: Send + Default>(e: &Elf, pick: impl Fn(u64, &[u8], usize, usize, &mut Vec<u32>) + Sync, f: impl Fn(u64, &[u8], &[u32], &mut T) + Sync) -> Vec<T> {
    let mut all = vec![];
    for s in e.segs.iter().filter(|s| s.exec) {
        let code = &e.data[s.off..s.off + s.len];
        e.data.prefault(s.off, s.len);
        let step = if code.len() < 1 << 20 { code.len().max(1) } else { (code.len() / (threads() * 16)).clamp(1 << 16, 1 << 18) & !63 };
        all.extend(share(code.len(), step, |r, (out, c): &mut (T, Vec<u32>)| { c.clear(); pick(s.va, code, r.start, r.end, c); f(s.va, code, c, out) }).into_iter().map(|x| x.0));
    }
    all
}
/// The field at offset `c`: its target if relative and nothing follows it, and its raw value.
#[inline(always)]
fn field(code: &[u8], va: u64, c: u32, mask: u64) -> (u64, u32) {
    let v = u32::from_le_bytes(code[c as usize..c as usize + 4].try_into().unwrap());
    ((va + c as u64 + 4).wrapping_add(v as i32 as i64 as u64) & mask, v)
}

/// Every reference from code into `ranges` (sorted, not overlapping).
pub fn refs(e: &Elf, ranges: &[(u64, u64)]) -> Vec<Ref> {
    if ranges.is_empty() { return vec![] }
    let mut all = if e.arch.x86() {
        // Code may also fetch the address from a table the loader filled in; follow it one step.
        let via: Vec<(u64, u64)> = e.table_ptrs().iter().copied().filter(|v| inside(ranges, v.1)).collect();
        if via.is_empty() { refs_x86(e, ranges) } else {
            let mut r = ranges.to_vec();
            r.extend(via.iter().filter(|v| !inside(ranges, v.0)).map(|v| (v.0, v.0 + 1)));
            r.sort_unstable();
            let mut v = refs_x86(e, &r);
            for x in &mut v { if let Ok(k) = via.binary_search_by_key(&x.target, |v| v.0) { x.target = via[k].1 } }
            v
        }
    } else { refs_step(e, ranges) };
    all.sort_unstable();
    all.dedup();
    all
}
fn refs_x86(e: &Elf, ranges: &[(u64, u64)]) -> Vec<Ref> {
    crate::tick("  tables followed");
    let win = windows(ranges);
    let map = Coarse::new(ranges);
    let small = e.arch == Arch::X86;
    let mask = if small { 0xffff_ffff } else { u64::MAX };
    // Where addresses are fixed a field may hold one directly; 32-bit libraries measure from their GOT.
    let mut bias: Vec<u32> = vec![];
    if !e.pie { bias.push(0) }
    if small && e.got != 0 { bias.push(e.got as u32) }
    let pick = |va: u64, code: &[u8], a: usize, b: usize, c: &mut Vec<u32>| {
        filter(code, va, a, b, &win, &bias, c);
        c.retain(|&c| { let (t, v) = field(code, va, c, mask); map.may(t) || map.may(t.wrapping_add(4)) || bias.iter().any(|b| map.may(v.wrapping_add(*b) as u64)) });
        c.sort_unstable();
    };
    sweep(e, pick, |va, code, cand, out: &mut Vec<Ref>| {
        let mut w = Walk::default();
        let mut done: Option<Func> = None;
        for &c in cand {
            let (t, v) = field(code, va, c, mask);
            if !([0, 1, 2, 4].iter().any(|k| inside(ranges, t.wrapping_add(*k))) || bias.iter().any(|b| inside(ranges, v.wrapping_add(*b) as u64))) { continue }
            let at = va + c as u64;
            if !small { w.visit(e, at, ranges, out); continue }
            // 32-bit code needs its registers followed from the start of the function.
            if done.is_some_and(|f| at >= f.start && at < f.end) { continue }
            match e.func_at(at) { None => stray(e, at, ranges, out), Some(f) => { done = Some(f); isa::each(e, f, |i| collect(i, f, ranges, out)) } }
        }
    }).into_iter().flatten().collect()
}
fn collect(i: &isa::Ins, f: Func, ranges: &[(u64, u64)], out: &mut Vec<Ref>) { for &(t, kind) in i.refs() { if inside(ranges, t) { out.push(Ref { target: t, site: i.ip, func: f.start, fend: f.end, kind }) } } }
fn refs_step(e: &Elf, ranges: &[(u64, u64)]) -> Vec<Ref> {
    let fs = e.funcs();
    let gaps = gaps(e);
    let mut v: Vec<Ref> = share(fs.len(), 64, |r, out: &mut Vec<Ref>| for f in &fs[r] { isa::each(e, *f, |i| collect(i, *f, ranges, out)) }).into_iter().flatten().collect();
    // Import stubs are not callers of anything; neither is padding.
    for g in gaps { isa::each(e, g, |i| if !e.is_stub(i.ip) { let n = v.len(); collect(i, Func { start: 0, end: 0, thumb: false }, ranges, &mut v); if v.len() > n { v[n..].iter_mut().for_each(|r| r.func = 0) } }) }
    v
}
/// Code that no known function covers.
pub fn gaps(e: &Elf) -> Vec<Func> {
    let mut out = vec![];
    let fs = e.funcs();
    for s in e.segs.iter().filter(|s| s.exec) {
        let end = s.va + s.len as u64;
        let mut at = s.va;
        for f in &fs[fs.partition_point(|f| f.start < s.va)..] { if f.start >= end { break } if f.start > at { out.push(Func { start: at, end: f.start, thumb: f.thumb }) } at = at.max(f.end) }
        if at < end { out.push(Func { start: at, end, thumb: fs.last().is_some_and(|f| f.thumb) }) }
    }
    out.retain(|g| e.slice(g.start, g.end).is_some_and(|b| b.iter().any(|x| !matches!(x, 0 | 0x90 | 0xcc))));
    out
}

/// Walks a function instruction by instruction so boundaries are real, not guessed.
#[derive(Default)]
struct Walk { f: Option<Func>, ip: u64 }
impl Walk {
    fn visit(&mut self, e: &Elf, at: u64, ranges: &[(u64, u64)], out: &mut Vec<Ref>) {
        if !self.f.is_some_and(|f| at >= f.start && at < f.end) { self.f = e.func_at(at); self.ip = self.f.map_or(0, |f| f.start) }
        let Some(f) = self.f else { return stray(e, at, ranges, out) };
        let Some(b) = e.slice(f.start, f.end) else { return };
        while self.ip <= at {
            let o = (self.ip - f.start) as usize;
            let Some(x) = b.get(o..) else { return };
            let n = crate::len::len(x).unwrap_or_else(|| Decoder::with_ip(64, x, self.ip, DecoderOptions::NONE).decode().len()).max(1);
            let here = self.ip;
            self.ip += n as u64;
            if self.ip > at { let mut d = Decoder::with_ip(64, x, here, DecoderOptions::NONE); let i = d.decode(); collect(&isa::Cur::new(e, f).view(&d, &i), f, ranges, out) }
        }
    }
}

/// A hit in code that no function record covers (hand-written assembly, leftovers of a binary
/// optimiser). There is no function start to walk from, so accept only the usual opcodes right
/// before the field, and report it with function 0 so nobody mistakes it for a confirmed one.
fn stray(e: &Elf, at: u64, ranges: &[(u64, u64)], out: &mut Vec<Ref>) {
    let Some(b) = e.slice(at.saturating_sub(3), at + 4).filter(|b| b.len() == 7) else { return };
    if e.is_stub(at) { return }
    let back = match (b[0], b[1], b[2]) {
        (_, _, 0xe8 | 0xe9) => 1,
        (_, 0x0f, 0x80..=0x8f) | (_, 0xff, 0x15 | 0x25) => 2,
        (0x48 | 0x4c, 0x8d | 0x8b, m) if m & 0xc7 == 5 && e.arch == Arch::X64 => 3,
        (_, _, 0xb8..=0xbf | 0x68 | 0xa1 | 0xa3) if !e.pie => 1,
        _ => return,
    };
    let f = Func { start: 0, end: 0, thumb: false };
    let mut d = Decoder::with_ip(if e.arch == Arch::X64 { 64 } else { 32 }, &b[3 - back..], at - back as u64, DecoderOptions::NONE);
    let i = d.decode();
    collect(&isa::Cur::new(e, f).view(&d, &i), f, ranges, out);
}

/// Compilers split rarely-run code into separate `.cold` pieces with their own unwind record.
/// A piece is never called and only one function branches into it: that function is its parent.
/// Returns piece start -> parent start for each such function in `fs` (sorted, unique).
pub fn parents(e: &Elf, fs: &[(u64, u64)]) -> HashMap<u64, u64> {
    if fs.is_empty() { return Default::default() }
    // Windows records this itself.
    if !e.pieces.is_empty() { return fs.iter().filter_map(|f| Some((f.0, *e.pieces.get(&f.0)?))).collect() }
    if e.guessed() { return Default::default() }
    let called: Vec<AtomicBool> = fs.iter().map(|_| AtomicBool::new(false)).collect();
    // Block table: which function range covers, or is the first after, each 256 bytes of code.
    let base = fs[0].0;
    let mut table = vec![0u32; ((fs[fs.len() - 1].1 - base) >> 8) as usize + 1];
    let mut i = 0;
    for (k, t) in table.iter_mut().enumerate() { while i < fs.len() && fs[i].1 <= base + ((k as u64) << 8) { i += 1 } *t = i as u32; }
    let find = |t: u64| -> Option<usize> { let mut i = *table.get((t.wrapping_sub(base) >> 8) as usize)? as usize; while i < fs.len() && fs[i].1 <= t { i += 1 } (i < fs.len() && fs[i].0 <= t).then_some(i) };
    // Keep only branches that cross into another function; a call settles it at once.
    let see = |t: u64, at: u64, call: bool, out: &mut Vec<(usize, u64)>| { let Some(i) = find(t) else { return }; if call { if t == fs[i].0 { called[i].store(true, Relaxed) } } else if !(at >= fs[i].0 && at < fs[i].1) && !called[i].load(Relaxed) { out.push((i, at)) } };
    let parts: Vec<Vec<(usize, u64)>> = if e.arch.x86() {
        let mask = if e.arch == Arch::X86 { 0xffff_ffff } else { u64::MAX };
        sweep(e, |_, code, a, b, c| branches(code, a, b, c), |va, code, cand, out: &mut Vec<(usize, u64)>| for &c in cand { see(field(code, va, c, mask).0, va + c as u64, code[c as usize - 1] == 0xe8, out) })
    } else {
        let all = e.funcs();
        share(all.len(), 64, |r, out: &mut Vec<(usize, u64)>| for f in &all[r] { isa::each(e, *f, |i| if matches!(i.flow, Flow::Call | Flow::Jump | Flow::Branch) { let t = i.refs()[0].0; if i.flow == Flow::Call || t < f.start || t >= f.end { see(t, i.ip, i.flow == Flow::Call, out) } }) })
    };
    let mut c: Vec<(usize, u64)> = parts.into_iter().flatten().filter(|x| !called[x.0].load(Relaxed)).collect();
    c.sort_unstable();
    let mut m = HashMap::default();
    for g in c.chunk_by(|a, b| a.0 == b.0) {
        let f = fs[g[0].0];
        // Two different sources: a shared tail-call target, not a split-off piece.
        let Some(p) = e.func_at(g[0].1).filter(|p| g.iter().all(|x| x.1 >= p.start && x.1 < p.end)) else { continue };
        let mut r = vec![];
        isa::each(e, p, |i| if g.iter().any(|x| x.1 >= i.ip && x.1 < i.next()) { collect(i, p, &[f], &mut r) });
        // Entered in the middle, or by a conditional jump. The latter could also be a conditional tail
        // call, so an aligned start (real functions are aligned, pieces rarely) needs a jump back too.
        let middle = r.iter().any(|r| r.target != f.0);
        let cond = || r.iter().any(|r| r.kind == Kind::Branch) && (f.0 % 16 != 0 || jumps_into(e, f, p));
        if middle || cond() { m.insert(f.0, p.start); }
    }
    m
}
fn jumps_into(e: &Elf, f: (u64, u64), p: Func) -> bool {
    let mut hit = false;
    isa::each(e, Func { start: f.0, end: f.1, thumb: p.thumb }, |i| hit |= matches!(i.flow, Flow::Jump | Flow::Branch) && { let t = i.refs()[0].0; t > p.start && t < p.end });
    hit
}
