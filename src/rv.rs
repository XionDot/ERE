//! RISC-V instructions (32 and 64 bit, with compressed ones) in the common language.
use crate::ir::{self, *};

fn x(n: u32) -> E { if n == 0 { k(0) } else { r(n as Reg) } }
fn fr(n: u32, w: u8) -> E { if w == 8 { r(FP + n as Reg) } else { un(U::Zx, 4, r(FP + n as Reg)) } }
struct L<'a> { o: &'a mut Vec<S>, /** Register width. */ z: u8 }
impl L<'_> {
    fn put(&mut self, d: u32, e: E) { if d != 0 { self.o.push(S::Set(d as Reg, e)) } }
    /// Single floats are kept with ones above them.
    fn fp(&mut self, d: u32, w: u8, e: E) { self.o.push(S::Set(FP + d as Reg, if w == 8 { e } else { bi(B::Or, 8, e, k(0xffff_ffff_0000_0000)) })) }
    fn addr(&self, b: u32, i: i64) -> E { bi(B::Add, self.z, x(b), k(i as u64 & mask(self.z))) }
    fn load(&mut self, d: u32, a: E, n: u8, signed: bool) { let z = self.z; self.put(d, if signed && n < z { un(U::Zx, z, un(U::Sx, n, ld(a, n))) } else { ld(a, n) }) }
    /// A 32-bit result on a 64-bit machine is sign-extended.
    fn w(&mut self, d: u32, e: E) { self.put(d, un(U::Sx, 4, e)) }
    fn jal(&mut self, d: u32, t: To, back: u64) { if d == 0 { self.o.push(S::Jmp(t)) } else { self.o.push(S::Set(d as Reg, k(back))); self.o.push(S::Call(t)) } }
}
fn s(v: u32, bits: u32) -> i64 { ((v as i64) << (64 - bits)) >> (64 - bits) }

pub fn lift(w: u32, pc: u64, z: u8, o: &mut Vec<S>) -> u64 {
    let n = o.len();
    let mut l = L { o, z };
    let small = w & 3 != 3;
    if (if small { short(&mut l, w & 0xffff, pc) } else { long(&mut l, w, pc) }).is_none() { o.truncate(n); o.push(S::No(if small { if w & 0xffff == 0 { "trap".into() } else { format!("{:04x}", w & 0xffff) } } else { format!("{w:08x}") })) }
    if small { 2 } else { 4 }
}
fn long(l: &mut L, w: u32, pc: u64) -> Option<()> {
    let z = l.z; let m = mask(z);
    let (rd, f3, a, b, f7) = (w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25);
    let i = s(w >> 20, 12);
    let at = |t: i64| pc.wrapping_add(t as u64) & m;
    match w >> 2 & 31 {
        0 => { if f3 == 7 || z == 4 && (f3 == 3 || f3 == 6) { return None } let e = l.addr(a, i); l.load(rd, e, 1 << (f3 & 3), f3 < 4) }
        8 => { if f3 > 3 || z == 4 && f3 == 3 { return None } let i = s(f7 << 5 | rd, 12); let e = l.addr(a, i); l.o.push(S::St(e, x(b), 1 << f3)) }
        1 => { let e = l.addr(a, i); match f3 { 2 => l.fp(rd, 4, ld(e, 4)), 3 => l.fp(rd, 8, ld(e, 8)), _ => return None } }
        9 => { let i = s(f7 << 5 | rd, 12); let e = l.addr(a, i); match f3 { 2 => l.o.push(S::St(e, r(FP + b as Reg), 4)), 3 => l.o.push(S::St(e, r(FP + b as Reg), 8)), _ => return None } }
        3 => {} // fence
        4 => { let e = imm(l, w, f3, a, i, z)?; l.put(rd, e) }
        6 if z == 8 => { let e = match f3 { 0 => bi(B::Add, 4, x(a), k(i as u64)), 1 if f7 == 0 => bi(B::Shl, 4, x(a), k(b as u64)), 5 if f7 == 0 => bi(B::Shr, 4, x(a), k(b as u64)), 5 if f7 == 32 => bi(B::Sar, 4, x(a), k(b as u64)),
            1 if f7 >> 1 == 4 => { l.put(rd, bi(B::Shl, 8, un(U::Zx, 4, x(a)), k((w >> 20 & 63) as u64))); return Some(()) } 1 if f7 == 0x30 => match b { 0 => un(U::Clz, 4, x(a)), 1 => un(U::Ctz, 4, x(a)), 2 => un(U::Pop, 4, x(a)), _ => return None }, 5 if f7 == 0x30 => bi(B::Ror, 4, x(a), k(b as u64)), _ => return None }; l.w(rd, e) }
        5 => l.put(rd, k(at((w & 0xffff_f000) as i32 as i64))),
        13 => l.put(rd, k((w & 0xffff_f000) as i32 as i64 as u64 & m)),
        12 => { let e = reg(w, f7, f3, a, b, z)?; l.put(rd, e) }
        14 if z == 8 => {
            let (p, q) = (x(a), x(b)); let n = || bi(B::And, 8, x(b), k(31));
            let e = match (f7, f3) { (0, 0) => bi(B::Add, 4, p, q), (32, 0) => bi(B::Sub, 4, p, q), (0, 1) => bi(B::Shl, 4, p, n()), (0, 5) => bi(B::Shr, 4, p, n()), (32, 5) => bi(B::Sar, 4, p, n()), (1, 0) => bi(B::Mul, 4, p, q), (1, 4) => bi(B::DivS, 4, p, q), (1, 5) => bi(B::DivU, 4, p, q), (1, 6) => bi(B::RemS, 4, p, q), (1, 7) => bi(B::RemU, 4, p, q),
                (4, 0) => { l.put(rd, bi(B::Add, 8, un(U::Zx, 4, p), q)); return Some(()) } (16, 2 | 4 | 6) => { l.put(rd, bi(B::Add, 8, bi(B::Shl, 8, un(U::Zx, 4, p), k(f3 as u64 / 2)), q)); return Some(()) } (4, 4) if b == 0 => { l.put(rd, un(U::Zx, 2, p)); return Some(()) } (0x30, 5) => bi(B::Ror, 4, p, n()), (0x30, 1) => bi(B::Ror, 4, p, un(U::Neg, 4, q)), _ => return None };
            l.w(rd, e)
        }
        24 => { let t = at(s((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13)); let c = test(f3, x(a), x(b), z)?; l.o.push(S::Br(c, t)) }
        25 => { if f3 != 0 { return None } let e = l.addr(a, i); if rd == 0 && a == 1 && i == 0 { l.o.push(S::Ret) } else if rd == 0 { l.o.push(S::Jmp(To::Reg(e))) } else { l.o.push(S::Set(TMP, e)); l.jal(rd, To::Reg(r(TMP)), pc + 4) } }
        27 => { let t = at(s((w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21)); l.jal(rd, To::At(t), pc + 4) }
        28 => { if f3 == 0 { return None } let c = w >> 20; if c > 3 { return None } l.put(rd, k(0)) } // float status: nothing recorded
        11 => { // atomics: nothing else runs, so they are ordinary
            let n = match f3 { 2 => 4u8, 3 if z == 8 => 8, _ => return None };
            l.o.push(S::Set(TMP, x(a)));
            let old = if n < z { un(U::Sx, 4, r(TMP + 1)) } else { r(TMP + 1) };
            if f7 >> 2 == 3 { l.o.push(S::St(r(TMP), x(b), n)); l.put(rd, k(0)); return Some(()) }
            l.o.push(S::Set(TMP + 1, ld(r(TMP), n)));
            let (p, q) = (r(TMP + 1), x(b));
            let e = match f7 >> 2 { 2 => { l.put(rd, old); return Some(()) } 1 => q, 0 => bi(B::Add, n, p, q), 4 => bi(B::Xor, n, p, q), 12 => bi(B::And, n, p, q), 8 => bi(B::Or, n, p, q), 16 => sel(bi(B::LtS, n, p.clone(), q.clone()), p, q), 20 => sel(bi(B::LtS, n, q.clone(), p.clone()), p, q), 24 => sel(bi(B::LtU, n, p.clone(), q.clone()), p, q), 28 => sel(bi(B::LtU, n, q.clone(), p.clone()), p, q), _ => return None };
            l.o.push(S::St(r(TMP), e, n)); l.put(rd, old)
        }
        t @ 16..=19 => { let n = match f7 & 3 { 0 => 4, 1 => 8, _ => return None }; let (p, q, c) = (fr(a, n), fr(b, n), fr(w >> 27, n)); let neg = |e| un(U::FNeg, n, e); let e = match t { 16 => [p, q, c], 17 => [p, q, neg(c)], 18 => [neg(p), q, c], _ => [neg(p), q, neg(c)] }; l.fp(rd, n, E::Fma(n, Box::new(e))) }
        20 => float(l, rd, f3, a, b, f7)?,
        _ => return None,
    }
    Some(())
}
fn test(f3: u32, a: E, b: E, z: u8) -> Option<E> { Some(match f3 { 0 => bi(B::Eq, z, a, b), 1 => bi(B::Ne, z, a, b), 4 => bi(B::LtS, z, a, b), 5 => bi(B::LeS, z, b, a), 6 => bi(B::LtU, z, a, b), 7 => bi(B::LeU, z, b, a), _ => return None }) }
fn imm(_: &L, w: u32, f3: u32, a: u32, i: i64, z: u8) -> Option<E> {
    let (sh, top) = ((w >> 20 & if z == 8 { 63 } else { 31 }) as u64, w >> 26);
    let (p, c) = (x(a), k(i as u64 & mask(z)));
    Some(match f3 {
        0 => bi(B::Add, z, p, c), 2 => bi(B::LtS, z, p, c), 3 => bi(B::LtU, z, p, c), 4 => bi(B::Xor, z, p, c), 6 => bi(B::Or, z, p, c), 7 => bi(B::And, z, p, c),
        1 => match top { 0 => bi(B::Shl, z, p, k(sh)), 0x18 if w >> 25 & 1 == 0 => match w >> 20 & 31 { 0 => un(U::Clz, z, p), 1 => un(U::Ctz, z, p), 2 => un(U::Pop, z, p), 4 => un(U::Zx, z, un(U::Sx, 1, p)), 5 => un(U::Zx, z, un(U::Sx, 2, p)), _ => return None }, 0x12 => bi(B::And, z, p, k(!(1 << sh))), 0x1a => bi(B::Xor, z, p, k(1 << sh)), 0x0a => bi(B::Or, z, p, k(1 << sh)), _ => return None },
        _ => match top { 0 => bi(B::Shr, z, p, k(sh)), 0x10 => bi(B::Sar, z, p, k(sh)), 0x18 => bi(B::Ror, z, p, k(sh)), 0x12 => bi(B::And, z, bi(B::Shr, z, p, k(sh)), k(1)), _ => match w >> 20 { 0x6b8 if z == 8 => un(U::Bswap, 8, p), 0x698 if z == 4 => un(U::Bswap, 4, p), _ => return None } },
    })
}
fn reg(w: u32, f7: u32, f3: u32, a: u32, b: u32, z: u8) -> Option<E> {
    let _ = w;
    let (p, q) = (x(a), x(b)); let n = || bi(B::And, z, x(b), k(z as u64 * 8 - 1));
    Some(match (f7, f3) {
        (0, 0) => bi(B::Add, z, p, q), (32, 0) => bi(B::Sub, z, p, q), (0, 1) => bi(B::Shl, z, p, n()), (0, 2) => bi(B::LtS, z, p, q), (0, 3) => bi(B::LtU, z, p, q), (0, 4) => bi(B::Xor, z, p, q), (0, 5) => bi(B::Shr, z, p, n()), (32, 5) => bi(B::Sar, z, p, n()), (0, 6) => bi(B::Or, z, p, q), (0, 7) => bi(B::And, z, p, q),
        (1, 0) => bi(B::Mul, z, p, q), (1, 1) => bi(B::MulHS, z, p, q), (1, 2) => bi(B::MulHSU, z, p, q), (1, 3) => bi(B::MulHU, z, p, q), (1, 4) => bi(B::DivS, z, p, q), (1, 5) => bi(B::DivU, z, p, q), (1, 6) => bi(B::RemS, z, p, q), (1, 7) => bi(B::RemU, z, p, q),
        (16, 2 | 4 | 6) => bi(B::Add, z, bi(B::Shl, z, p, k(f3 as u64 / 2)), q), (32, 7) => bi(B::And, z, p, un(U::Not, z, q)), (32, 6) => bi(B::Or, z, p, un(U::Not, z, q)), (32, 4) => un(U::Not, z, bi(B::Xor, z, p, q)),
        (5, 4) => sel(bi(B::LtS, z, p.clone(), q.clone()), p, q), (5, 5) => sel(bi(B::LtU, z, p.clone(), q.clone()), p, q), (5, 6) => sel(bi(B::LtS, z, q.clone(), p.clone()), p, q), (5, 7) => sel(bi(B::LtU, z, q.clone(), p.clone()), p, q),
        (0x30, 5) => bi(B::Ror, z, p, n()), (0x30, 1) => bi(B::Ror, z, p, un(U::Neg, z, q)), (4, 4) if z == 4 && b == 0 => un(U::Zx, 2, p),
        (0x24, 1) => bi(B::And, z, p, un(U::Not, z, bi(B::Shl, z, k(1), n()))), (0x24, 5) => bi(B::And, z, bi(B::Shr, z, p, n()), k(1)), (0x34, 1) => bi(B::Xor, z, p, bi(B::Shl, z, k(1), n())), (0x14, 1) => bi(B::Or, z, p, bi(B::Shl, z, k(1), n())),
        (7, 5) => sel(bi(B::Eq, z, q, k(0)), k(0), p), (7, 7) => sel(bi(B::Ne, z, q, k(0)), k(0), p),
        _ => return None,
    })
}
/// What RISC-V gives for a float that does not fit: the nearest end of the range, or the top one for "not a number".
fn whole(e: E, from: u8, to: u8, signed: bool, rm: u32) -> E {
    let e = match rm { 0 => un(U::FNear, from, e), 2 => un(U::FFloor, from, e), 3 => un(U::FCeil, from, e), 4 => un(U::FAway, from, e), 7 => un(U::FNear, from, e), _ => e };
    let nan = bi(B::FUno, from, e.clone(), e.clone());
    sel(nan, k(if signed { mask(to) >> 1 } else { mask(to) }), un(if signed { U::FS(to) } else { U::FU(to) }, from, e))
}
fn float(l: &mut L, rd: u32, f3: u32, a: u32, b: u32, f7: u32) -> Option<()> {
    let n = match f7 & 3 { 0 => 4u8, 1 => 8, _ => return None };
    let (p, q) = (fr(a, n), fr(b, n)); let z = l.z;
    let e = match f7 >> 2 {
        0 => bi(B::FAdd, n, p, q), 1 => bi(B::FSub, n, p, q), 2 => bi(B::FMul, n, p, q), 3 => bi(B::FDiv, n, p, q), 11 => un(U::FSqrt, n, p),
        4 => { if f3 > 2 { return None } if a == b { match f3 { 0 => p, 1 => un(U::FNeg, n, p), _ => un(U::FAbs, n, p) } } else { bi(B::FSgn(f3 as u8), n, p, q) } }
        5 => match f3 { 0 => bi(B::FMinN, n, p, q), 1 => bi(B::FMaxN, n, p, q), _ => return None },
        8 => { if n == 4 && b == 1 { un(U::FF(4), 8, fr(a, 8)) } else if n == 8 && b == 0 { un(U::FF(8), 4, fr(a, 4)) } else { return None } }
        20 => { l.put(rd, match f3 { 2 => bi(B::FEq, n, p, q), 1 => bi(B::FLt, n, p, q), 0 => bi(B::FLe, n, p, q), _ => return None }); return Some(()) }
        24 => { let (to, sg) = match b { 0 => (4, true), 1 => (4, false), 2 => (8, true), 3 => (8, false), _ => return None }; if to > z { return None } let e = whole(p, n, to, sg, f3); if to < z { l.w(rd, e) } else { l.put(rd, e) } return Some(()) }
        26 => match b { 0 => un(U::SF(n), 4, x(a)), 1 => un(U::UF(n), 4, x(a)), 2 if z == 8 => un(U::SF(n), 8, x(a)), 3 if z == 8 => un(U::UF(n), 8, x(a)), _ => return None },
        28 if f3 == 0 => { if n > z { return None } if n < z { l.w(rd, r(FP + a as Reg)) } else { l.put(rd, un(U::Zx, n, r(FP + a as Reg))) } return Some(()) }
        28 if f3 == 1 => { // which kind of number
            let bitsn = n as u64 * 8; let (mant, inf) = if n == 4 { (23, 0x7f80_0000u64) } else { (52, 0x7ff0_0000_0000_0000) }; let quiet = inf | 1 << (mant - 1);
            let neg = bi(B::Shr, n, p.clone(), k(bitsn - 1)); let m = bi(B::And, n, p, k(mask(n) >> 1));
            let g = |lo: u64| bi(B::LeU, n, k(lo), m.clone());
            let kind = |inf_: u64, normal: u64, sub: u64, zero: u64| sel(bi(B::Eq, n, m.clone(), k(inf)), k(inf_), sel(g(1 << mant), k(normal), sel(g(1), k(sub), k(zero))));
            l.put(rd, sel(g(quiet), k(512), sel(g(inf + 1), k(256), sel(neg, kind(1, 2, 4, 8), kind(128, 64, 32, 16))))); return Some(())
        }
        30 if f3 == 0 => { if n > z { return None } un(U::Zx, n, x(a)) }
        _ => return None,
    };
    l.fp(rd, n, e);
    Some(())
}
fn short(l: &mut L, h: u32, pc: u64) -> Option<()> {
    let z = l.z; let m = mask(z); let wide = z == 8;
    let b = |hi: u32, lo: u32| (h >> lo) & ((1 << (hi - lo + 1)) - 1);
    let (rd, r2, p, q) = (b(11, 7), b(6, 2), b(9, 7) + 8, b(4, 2) + 8);
    let i6 = s(b(12, 12) << 5 | b(6, 2), 6); let sh = (b(12, 12) << 5 | b(6, 2)) as u64;
    let at = |t: i64| pc.wrapping_add(t as u64) & m;
    let uw = b(5, 5) << 6 | b(12, 10) << 3 | b(6, 6) << 2; let ud = b(6, 5) << 6 | b(12, 10) << 3;
    match (h & 3, h >> 13) {
        (0, 0) => { let i = b(10, 7) << 6 | b(12, 11) << 4 | b(5, 5) << 3 | b(6, 6) << 2; if i == 0 { return None } let e = l.addr(2, i as i64); l.put(q, e) }
        (0, 1) => { let e = l.addr(p, ud as i64); l.fp(q, 8, ld(e, 8)) } (0, 2) => { let e = l.addr(p, uw as i64); l.load(q, e, 4, true) }
        (0, 3) => if wide { let e = l.addr(p, ud as i64); l.load(q, e, 8, true) } else { let e = l.addr(p, uw as i64); l.fp(q, 4, ld(e, 4)) },
        (0, 5) => { let e = l.addr(p, ud as i64); l.o.push(S::St(e, r(FP + q as Reg), 8)) } (0, 6) => { let e = l.addr(p, uw as i64); l.o.push(S::St(e, x(q), 4)) }
        (0, 7) => if wide { let e = l.addr(p, ud as i64); l.o.push(S::St(e, x(q), 8)) } else { let e = l.addr(p, uw as i64); l.o.push(S::St(e, r(FP + q as Reg), 4)) },
        (0, 4) => { // Zcb
            let u = b(5, 5) << 1 | b(6, 6); match b(12, 10) { 0 => { let e = l.addr(p, u as i64); l.load(q, e, 1, false) } 1 => { let e = l.addr(p, (b(5, 5) << 1) as i64); l.load(q, e, 2, b(6, 6) != 0) } 2 => { let e = l.addr(p, u as i64); l.o.push(S::St(e, x(q), 1)) } 3 => { let e = l.addr(p, (b(5, 5) << 1) as i64); l.o.push(S::St(e, x(q), 2)) } _ => return None }
        }
        (1, 0) => { let e = l.addr(rd, i6); l.put(rd, e) }
        (1, 1) if wide => { if rd == 0 { return None } l.w(rd, bi(B::Add, 4, x(rd), k(i6 as u64))) }
        (1, 1) | (1, 5) => { let t = at(s(b(12, 12) << 11 | b(8, 8) << 10 | b(10, 9) << 8 | b(6, 6) << 7 | b(7, 7) << 6 | b(2, 2) << 5 | b(11, 11) << 4 | b(5, 3) << 1, 12)); l.jal((h >> 13 == 1) as u32, To::At(t), pc + 2) }
        (1, 2) => l.put(rd, k(i6 as u64 & m)),
        (1, 3) if rd == 2 => { let i = s(b(12, 12) << 9 | b(4, 3) << 7 | b(5, 5) << 6 | b(2, 2) << 5 | b(6, 6) << 4, 10); let e = l.addr(2, i); l.put(2, e) }
        (1, 3) => l.put(rd, k((i6 << 12) as u64 & m)),
        (1, 4) => match b(11, 10) {
            0 => l.put(p, bi(B::Shr, z, x(p), k(sh))), 1 => l.put(p, bi(B::Sar, z, x(p), k(sh))), 2 => l.put(p, bi(B::And, z, x(p), k(i6 as u64 & m))),
            _ => match (b(12, 12), b(6, 5)) { (0, 0) => l.put(p, bi(B::Sub, z, x(p), x(q))), (0, 1) => l.put(p, bi(B::Xor, z, x(p), x(q))), (0, 2) => l.put(p, bi(B::Or, z, x(p), x(q))), (0, _) => l.put(p, bi(B::And, z, x(p), x(q))), (1, 0) if wide => l.w(p, bi(B::Sub, 4, x(p), x(q))), (1, 1) if wide => l.w(p, bi(B::Add, 4, x(p), x(q))), (1, 2) => l.put(p, bi(B::Mul, z, x(p), x(q))),
                (1, 3) => { let a = x(p); let e = match b(4, 2) { 0 => un(U::Zx, 1, a), 1 => un(U::Zx, z, un(U::Sx, 1, a)), 2 => un(U::Zx, 2, a), 3 => un(U::Zx, z, un(U::Sx, 2, a)), 4 if wide => un(U::Zx, 4, a), 5 => un(U::Not, z, a), _ => return None }; l.put(p, e) } _ => return None },
        },
        (1, 6 | 7) => { let t = at(s(b(12, 12) << 8 | b(6, 5) << 6 | b(2, 2) << 5 | b(11, 10) << 3 | b(4, 3) << 1, 9)); l.o.push(S::Br(bi(if h >> 13 == 6 { B::Eq } else { B::Ne }, z, x(p), k(0)), t)) }
        (2, 0) => l.put(rd, bi(B::Shl, z, x(rd), k(sh))),
        (2, 1) => { let e = l.addr(2, (b(4, 2) << 6 | b(12, 12) << 5 | b(6, 5) << 3) as i64); l.fp(rd, 8, ld(e, 8)) }
        (2, 2) => { let e = l.addr(2, (b(3, 2) << 6 | b(12, 12) << 5 | b(6, 4) << 2) as i64); l.load(rd, e, 4, true) }
        (2, 3) => if wide { let e = l.addr(2, (b(4, 2) << 6 | b(12, 12) << 5 | b(6, 5) << 3) as i64); l.load(rd, e, 8, true) } else { let e = l.addr(2, (b(3, 2) << 6 | b(12, 12) << 5 | b(6, 4) << 2) as i64); l.fp(rd, 4, ld(e, 4)) },
        (2, 4) => match (b(12, 12), rd, r2) {
            (0, 0, _) | (1, 0, _) => return None, (0, 1, 0) => l.o.push(S::Ret), (0, _, 0) => l.o.push(S::Jmp(To::Reg(x(rd)))), (0, ..) => l.put(rd, x(r2)),
            (1, _, 0) => { l.o.push(S::Set(TMP, x(rd))); l.jal(1, To::Reg(r(TMP)), pc + 2) } _ => l.put(rd, bi(B::Add, z, x(rd), x(r2))),
        },
        (2, 5) => { let e = l.addr(2, (b(9, 7) << 6 | b(12, 10) << 3) as i64); l.o.push(S::St(e, r(FP + r2 as Reg), 8)) }
        (2, 6) => { let e = l.addr(2, (b(8, 7) << 6 | b(12, 9) << 2) as i64); l.o.push(S::St(e, x(r2), 4)) }
        (2, 7) => if wide { let e = l.addr(2, (b(9, 7) << 6 | b(12, 10) << 3) as i64); l.o.push(S::St(e, x(r2), 8)) } else { let e = l.addr(2, (b(8, 7) << 6 | b(12, 9) << 2) as i64); l.o.push(S::St(e, r(FP + r2 as Reg), 4)) },
        _ => return None,
    }
    let _ = ir::HI;
    Some(())
}
