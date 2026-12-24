//! 32-bit MIPS instructions in the common language. The instruction after a branch runs before the
//! branch takes effect, so the two are translated as one.
use crate::ir::{self, *};

const LO: Reg = 64; const HIR: Reg = 65; const FCC: Reg = 66;
fn x(n: u32) -> E { if n == 0 { k(0) } else { r(n as Reg) } }
fn fr(n: u32, w: u8) -> E { if w == 8 { bi(B::Or, 8, un(U::Zx, 4, r(FP + (n & 30) as Reg)), bi(B::Shl, 8, r(FP + (n | 1) as Reg), k(32))) } else { un(U::Zx, 4, r(FP + n as Reg)) } }
struct L<'a> { o: &'a mut Vec<S>, be: bool }
impl L<'_> {
    fn put(&mut self, d: u32, e: E) { if d != 0 { self.o.push(S::Set(d as Reg, e)) } }
    fn fp(&mut self, d: u32, w: u8, e: E) { if w == 8 { self.o.push(S::Set(TMP + 3, e)); self.o.push(S::Set(FP + (d & 30) as Reg, un(U::Zx, 4, r(TMP + 3)))); self.o.push(S::Set(FP + (d | 1) as Reg, bi(B::Shr, 8, r(TMP + 3), k(32)))) } else { self.o.push(S::Set(FP + d as Reg, e)) } }
    fn hilo(&mut self, e: E) { self.o.push(S::Set(TMP, e)); self.o.push(S::Set(LO, un(U::Zx, 4, r(TMP)))); self.o.push(S::Set(HIR, bi(B::Shr, 8, r(TMP), k(32)))) }
}
/// Translate at `pc`; `w` gives the instruction at an offset. Returns the length.
/// `whole`: for reading, where the two halves of an unaligned load or store are better seen as one.
pub fn lift(pc: u64, be: bool, w: &dyn Fn(u64) -> Option<u32>, whole: bool, o: &mut Vec<S>) -> Option<u64> {
    let i = w(0)?;
    let plain = |o: &mut Vec<S>, i: u32, at: i64| {
        let op = i >> 26;
        if whole && matches!(op, 0x22 | 0x26 | 0x2a | 0x2e) {
            let left = op & 4 == 0; let low = left == be; let off = |i: u32| i as i16 as i64; let mate = |n: i64| w((at + n * 4) as u64).is_some_and(|j| j >> 26 == op ^ 4 && j >> 16 & 0x3ff == i >> 16 & 0x3ff && off(j) - off(i) == if low { 3 } else { -3 });
            if (1..=12).any(|n| mate(n) || mate(-n)) {
                if low { let (t, a) = (i >> 16 & 31, bi(B::Add, 4, x(i >> 21 & 31), k(off(i) as u64 & 0xffff_ffff))); if op & 8 == 0 { if t != 0 { o.push(S::Set(t as Reg, ld(a, 4))) } } else { o.push(S::St(a, x(t), 4)) } }
                return;
            }
        }
        plain(o, i, be)
    };
    let Some(b) = branch(i, pc) else { plain(o, i, 0); return Some(4) };
    let mut slot = vec![];
    let j = w(4)?;
    if branch(j, pc + 4).is_some() { return None }
    plain(&mut slot, j, 4);
    // The branch looks at its registers before the slot changes them.
    let keep = |e: E, o: &mut Vec<S>| if slot.iter().any(|s| matches!(s, S::Set(r, _) if e.has(&|x| *x == E::R(*r)))) { o.push(S::Set(TMP + 4, e)); r(TMP + 4) } else { e };
    match b {
        Br::If(c, t, likely) => { let c = keep(c, o); if likely { slot.push(S::Jmp(To::At(t))); o.push(S::If(c, slot)) } else { o.extend(slot); o.push(if c == k(1) { S::Jmp(To::At(t)) } else { S::Br(c, t) }) } }
        Br::Call(c, t) => { let c = keep(c, o); o.push(S::Set(31, k(pc + 8))); o.extend(slot); o.push(if c == k(1) { S::Call(To::At(t)) } else { S::If(c, vec![S::Call(To::At(t))]) }) }
        Br::Reg(n, link) => { if n == 31 && link == 0 { o.extend(slot); o.push(S::Ret) } else { let e = if link != 0 { o.push(S::Set(TMP + 4, x(n))); r(TMP + 4) } else { keep(x(n), o) }; if link != 0 { o.push(S::Set(link as Reg, k(pc + 8))) } o.extend(slot); o.push(if link != 0 { S::Call(To::Reg(e)) } else { S::Jmp(To::Reg(e)) }) } }
    }
    Some(8)
}
enum Br { If(E, u64, bool), Call(E, u64), Reg(u32, u32) }
fn branch(w: u32, pc: u64) -> Option<Br> {
    let (op, s, t) = (w >> 26, w >> 21 & 31, w >> 16 & 31);
    let to = pc.wrapping_add(4).wrapping_add(((w & 0xffff) as i16 as i64 * 4) as u64) & 0xffff_ffff;
    let far = (pc + 4) & 0xf000_0000 | ((w & 0x3ff_ffff) << 2) as u64;
    let z = k(0);
    Some(match op {
        0 if w & 0x3f == 8 => Br::Reg(s, 0), 0 if w & 0x3f == 9 => Br::Reg(s, w >> 11 & 31),
        1 => match t { 0 | 2 => Br::If(bi(B::LtS, 4, x(s), z), to, t == 2), 1 | 3 => Br::If(bi(B::LeS, 4, z, x(s)), to, t == 3), 16 => Br::Call(bi(B::LtS, 4, x(s), z), to), 17 => Br::Call(bi(B::LeS, 4, z, x(s)), to), _ => return None },
        2 => Br::If(k(1), far, false), 3 => Br::Call(k(1), far),
        4 | 20 => Br::If(bi(B::Eq, 4, x(s), x(t)), to, op == 20), 5 | 21 => Br::If(bi(B::Ne, 4, x(s), x(t)), to, op == 21),
        6 | 22 => Br::If(bi(B::LeS, 4, x(s), z), to, op == 22), 7 | 23 => Br::If(bi(B::LtS, 4, z, x(s)), to, op == 23),
        17 if s == 8 => { let c = r(FCC + (t >> 2) as Reg); Br::If(if t & 1 != 0 { bi(B::Ne, 4, c, z) } else { bi(B::Eq, 4, c, z) }, to, t & 2 != 0) }
        _ => return None,
    })
}
fn plain(o: &mut Vec<S>, w: u32, be: bool) { let n = o.len(); if one(&mut L { o, be }, w).is_none() { o.truncate(n); o.push(S::No(if w & 0xfc00003f == 13 { "trap".into() } else { format!("{w:08x}") })) } }
fn one(l: &mut L, w: u32) -> Option<()> {
    let (op, s, t, d, sh, fn_) = (w >> 26, w >> 21 & 31, w >> 16 & 31, w >> 11 & 31, (w >> 6 & 31) as u64, w & 63);
    let i = (w & 0xffff) as i16 as i64 as u64 & 0xffff_ffff; let u = (w & 0xffff) as u64;
    let (a, b) = (x(s), x(t));
    let at = bi(B::Add, 4, a.clone(), k(i));
    let wide = |sg: bool| if sg { bi(B::Mul, 8, un(U::Sx, 4, x(s)), un(U::Sx, 4, x(t))) } else { bi(B::Mul, 8, un(U::Zx, 4, x(s)), un(U::Zx, 4, x(t))) };
    let acc = bi(B::Or, 8, un(U::Zx, 4, r(LO)), bi(B::Shl, 8, r(HIR), k(32)));
    let n5 = |e: E| bi(B::And, 4, e, k(31));
    // Loads and stores of the parts of a word that straddles two.
    let part = |left: bool| { let o = bi(B::And, 4, at.clone(), k(3)); let o = if left == l.be { o } else { bi(B::Sub, 4, k(3), o) }; (bi(B::And, 4, at.clone(), k(0xffff_fffc)), bi(B::Shl, 4, o, k(3))) };
    match op {
        0 => match fn_ {
            0 => l.put(d, bi(B::Shl, 4, b, k(sh))), 2 if s & 1 != 0 => l.put(d, bi(B::Ror, 4, b, k(sh))), 2 => l.put(d, bi(B::Shr, 4, b, k(sh))), 3 => l.put(d, bi(B::Sar, 4, b, k(sh))),
            4 => l.put(d, bi(B::Shl, 4, b, n5(a))), 6 if sh & 1 != 0 => l.put(d, bi(B::Ror, 4, b, n5(a))), 6 => l.put(d, bi(B::Shr, 4, b, n5(a))), 7 => l.put(d, bi(B::Sar, 4, b, n5(a))),
            1 => { let c = r(FCC + (t >> 2) as Reg); if d != 0 { l.put(d, sel(if t & 1 != 0 { bi(B::Ne, 4, c, k(0)) } else { bi(B::Eq, 4, c, k(0)) }, a, x(d))) } }
            10 => l.put(d, sel(bi(B::Eq, 4, b, k(0)), a, x(d))), 11 => l.put(d, sel(bi(B::Ne, 4, b, k(0)), a, x(d))), 15 => {}
            16 => l.put(d, r(HIR)), 18 => l.put(d, r(LO)), 17 => l.o.push(S::Set(HIR, a)), 19 => l.o.push(S::Set(LO, a)),
            24 | 25 => { let e = wide(fn_ == 24); l.hilo(e) }
            26 | 27 => { let (q, m) = if fn_ == 26 { (B::DivS, B::RemS) } else { (B::DivU, B::RemU) }; l.o.push(S::Set(TMP, sel(bi(B::Eq, 4, b.clone(), k(0)), k(0), bi(q, 4, a.clone(), b.clone())))); l.o.push(S::Set(HIR, sel(bi(B::Eq, 4, b.clone(), k(0)), k(0), bi(m, 4, a, b)))); l.o.push(S::Set(LO, r(TMP))) }
            32 | 33 => l.put(d, bi(B::Add, 4, a, b)), 34 | 35 => l.put(d, bi(B::Sub, 4, a, b)), 36 => l.put(d, bi(B::And, 4, a, b)), 37 => l.put(d, bi(B::Or, 4, a, b)), 38 => l.put(d, bi(B::Xor, 4, a, b)), 39 => l.put(d, un(U::Not, 4, bi(B::Or, 4, a, b))),
            42 => l.put(d, bi(B::LtS, 4, a, b)), 43 => l.put(d, bi(B::LtU, 4, a, b)),
            // Traps: only the division check compilers add.
            52 => { l.o.push(S::If(bi(B::Eq, 4, a, b), vec![S::No("trap: division by zero".into())])) }
            _ => return None,
        },
        8 | 9 => l.put(t, at), 10 => l.put(t, bi(B::LtS, 4, a, k(i))), 11 => l.put(t, bi(B::LtU, 4, a, k(i))), 12 => l.put(t, bi(B::And, 4, a, k(u))), 13 => l.put(t, bi(B::Or, 4, a, k(u))), 14 => l.put(t, bi(B::Xor, 4, a, k(u))), 15 => l.put(t, k(u << 16)),
        28 => match fn_ { 2 => l.put(d, bi(B::Mul, 4, a, b)), 0 | 1 => { let e = bi(B::Add, 8, acc, wide(fn_ == 0)); l.hilo(e) } 4 | 5 => { let e = bi(B::Sub, 8, acc, wide(fn_ == 4)); l.hilo(e) } 32 => l.put(d, un(U::Clz, 4, a)), 33 => l.put(d, un(U::Clo, 4, a)), _ => return None },
        31 => match fn_ {
            0 => l.put(t, bi(B::And, 4, bi(B::Shr, 4, a, k(sh)), k((1u64 << (d + 1)) - 1))),
            4 => { let n = (d as u64 + 1).checked_sub(sh)?; let m = (1u64 << n) - 1; l.put(t, bi(B::Or, 4, bi(B::And, 4, b, k(!(m << sh) & 0xffff_ffff)), bi(B::Shl, 4, bi(B::And, 4, a, k(m)), k(sh)))) }
            32 => match sh { 2 => l.put(d, bi(B::Or, 4, bi(B::And, 4, bi(B::Shr, 4, b.clone(), k(8)), k(0xff00ff)), bi(B::And, 4, bi(B::Shl, 4, b, k(8)), k(0xff00_ff00)))), 16 => l.put(d, un(U::Zx, 4, un(U::Sx, 1, b))), 24 => l.put(d, un(U::Zx, 4, un(U::Sx, 2, b))), _ => return None },
            59 if d == 29 => l.put(t, bi(B::Add, 4, r(TMP + 15), k(0x7000))), _ => return None,
        },
        32 => l.put(t, un(U::Zx, 4, un(U::Sx, 1, ld(at, 1)))), 33 => l.put(t, un(U::Zx, 4, un(U::Sx, 2, ld(at, 2)))), 35 | 48 => l.put(t, ld(at, 4)), 36 => l.put(t, ld(at, 1)), 37 => l.put(t, ld(at, 2)),
        40 => l.o.push(S::St(at, b, 1)), 41 => l.o.push(S::St(at, b, 2)), 43 => l.o.push(S::St(at, b, 4)), 56 => { l.o.push(S::St(at, b, 4)); l.put(t, k(1)) }
        34 => { let (p, n) = part(true); l.put(t, bi(B::Or, 4, bi(B::Shl, 4, ld(p, 4), n.clone()), bi(B::And, 4, b, bi(B::Sub, 4, bi(B::Shl, 4, k(1), n), k(1))))) }
        38 => { let (p, n) = part(false); l.put(t, bi(B::Or, 4, bi(B::Shr, 4, ld(p, 4), n.clone()), bi(B::And, 4, b, un(U::Not, 4, bi(B::Shr, 4, k(0xffff_ffff), n))))) }
        42 => { let (p, n) = part(true); l.o.push(S::St(p.clone(), bi(B::Or, 4, bi(B::And, 4, ld(p, 4), un(U::Not, 4, bi(B::Shr, 4, k(0xffff_ffff), n.clone()))), bi(B::Shr, 4, b, n)), 4)) }
        46 => { let (p, n) = part(false); l.o.push(S::St(p.clone(), bi(B::Or, 4, bi(B::And, 4, ld(p, 4), bi(B::Sub, 4, bi(B::Shl, 4, k(1), n.clone()), k(1))), bi(B::Shl, 4, b, n)), 4)) }
        49 => l.fp(t, 4, ld(at, 4)), 53 => l.fp(t, 8, ld(at, 8)), 57 => l.o.push(S::St(at, r(FP + t as Reg), 4)), 61 => l.o.push(S::St(at, fr(t, 8), 8)), 51 => {}
        17 => {
            let (fs, fd, ft) = (d, w >> 6 & 31, t);
            match s {
                0 => { l.put(t, un(U::Zx, 4, r(FP + fs as Reg))); return Some(()) } 3 => { l.put(t, un(U::Zx, 4, r(FP + (fs | 1) as Reg))); return Some(()) } 4 => { l.o.push(S::Set(FP + fs as Reg, b)); return Some(()) } 7 => { l.o.push(S::Set(FP + (fs | 1) as Reg, b)); return Some(()) } 2 => { l.put(t, k(0)); return Some(()) } 6 => return Some(()),
                16 | 17 | 20 => {} _ => return None,
            }
            let n = if s == 17 { 8u8 } else { 4 }; let (a, b) = (fr(fs, n), fr(ft, n));
            if s == 20 { match fn_ { 32 => l.fp(fd, 4, un(U::SF(4), 4, a)), 33 => l.fp(fd, 8, un(U::SF(8), 4, a)), _ => return None } return Some(()) }
            let whole = |e: E| sel(bi(B::FUno, n, a.clone(), a.clone()), k(0x7fff_ffff), un(U::FS(4), n, e));
            match fn_ {
                0 => l.fp(fd, n, bi(B::FAdd, n, a, b)), 1 => l.fp(fd, n, bi(B::FSub, n, a, b)), 2 => l.fp(fd, n, bi(B::FMul, n, a, b)), 3 => l.fp(fd, n, bi(B::FDiv, n, a, b)), 4 => l.fp(fd, n, un(U::FSqrt, n, a)), 5 => l.fp(fd, n, un(U::FAbs, n, a)), 6 => l.fp(fd, n, a), 7 => l.fp(fd, n, un(U::FNeg, n, a)),
                13 => { let e = whole(a.clone()); l.fp(fd, 4, e) } 12 | 36 => { let e = whole(un(U::FNear, n, a.clone())); l.fp(fd, 4, e) } 14 => { let e = whole(un(U::FCeil, n, a.clone())); l.fp(fd, 4, e) } 15 => { let e = whole(un(U::FFloor, n, a.clone())); l.fp(fd, 4, e) }
                17 => { let c = r(FCC + (t >> 2) as Reg); l.fp(fd, n, sel(bi(if t & 1 != 0 { B::Ne } else { B::Eq }, 4, c, k(0)), a, fr(fd, n))) } 18 => l.fp(fd, n, sel(bi(B::Eq, 4, x(t), k(0)), a, fr(fd, n))), 19 => l.fp(fd, n, sel(bi(B::Ne, 4, x(t), k(0)), a, fr(fd, n))),
                32 if n == 8 => l.fp(fd, 4, un(U::FF(4), 8, a)), 33 if n == 4 => l.fp(fd, 8, un(U::FF(8), 4, a)),
                48..=63 => { let c = (w >> 8 & 7) as Reg; let (uno, eq, lt) = (fn_ & 1 != 0, fn_ & 2 != 0, fn_ & 4 != 0); let base = match (eq, lt) { (false, false) => None, (true, false) => Some(bi(B::FEq, n, a.clone(), b.clone())), (false, true) => Some(bi(B::FLt, n, a.clone(), b.clone())), _ => Some(bi(B::FLe, n, a.clone(), b.clone())) }; let un_ = bi(B::FUno, n, a, b); l.o.push(S::Set(FCC + c, match (base, uno) { (None, false) => k(0), (None, true) => un_, (Some(e), false) => e, (Some(e), true) => bi(B::Or, 4, e, un_) })) }
                _ => return None,
            }
        }
        19 => { // indexed and fused forms
            let (fd, fs) = (sh as u32, d); let at = bi(B::Add, 4, x(s), x(t));
            match fn_ { 0 => l.fp(fd, 4, ld(at, 4)), 1 => l.fp(fd, 8, ld(at, 8)), 8 => l.o.push(S::St(at, r(FP + fs as Reg), 4)), 9 => l.o.push(S::St(at, fr(fs, 8), 8)), 15 => {}
                32 | 33 | 40 | 41 | 48 | 49 | 56 | 57 => { let n = if fn_ & 1 != 0 { 8u8 } else { 4 }; let p = bi(B::FMul, n, fr(fs, n), fr(t, n)); let e = bi(if fn_ & 8 != 0 { B::FSub } else { B::FAdd }, n, p, fr(s, n)); l.fp(fd, n, if fn_ & 16 != 0 { un(U::FNeg, n, e) } else { e }) } _ => return None }
        }
        _ => return None,
    }
    let _ = ir::HI;
    Some(())
}
