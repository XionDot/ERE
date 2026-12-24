//! ARM64 instructions in the common language.
use crate::ir::{self, *};

const NONE: Reg = Reg::MAX;
/// Register `n` as a value; 31 reads as zero.
fn x(n: u32) -> E { if n == 31 { k(0) } else { r(n as Reg) } }
fn v(n: u32, w: u8) -> E { if w >= 8 { r(FP + n as Reg) } else { un(U::Zx, w, r(FP + n as Reg)) } }
pub fn cond(c: u32) -> E { E::Cc([C::Z, C::Nz, C::Ae, C::B, C::S, C::Ns, C::O, C::No, C::A, C::Be, C::Ge, C::L, C::G, C::Le, C::G, C::G][c as usize & 15], 0) }

struct L<'a> { o: &'a mut Vec<S>, w: u32 }
impl L<'_> {
    fn f(&self, hi: u32, lo: u32) -> u32 { (self.w >> lo) & ((1u64 << (hi - lo + 1)) - 1) as u32 }
    fn put(&mut self, d: u32, e: E) { if d != 31 { self.o.push(S::Set(d as Reg, e)) } }
    fn put_sp(&mut self, d: u32, e: E) { self.o.push(S::Set(d as Reg, e)) }
    /// Write the low part of a vector register; the rest becomes zero.
    fn fp(&mut self, d: u32, e: E) { self.o.push(S::Set(FP + d as Reg, e)); self.o.push(S::Set(FP + HI + d as Reg, k(0))) }
    fn flags(&mut self, op: Fo, w: u8, a: E, b: E, c: E) { self.o.push(S::Fl(0, Box::new(Fl { op, w, a, b, c }))) }
    fn vec(&mut self, op: Vf, w: u8, n: u8, d: u32, a: u32, b: u32, imm: u64) { let q = |n: u32| if n == 99 { NONE } else { n as Reg }; self.o.push(S::Vec(Box::new(Vo { op, w, n, d: q(d), a: q(a), b: q(b), imm }))) }
}
fn no(w: u32) -> S { S::No(format!("{w:08x}")) }

/// Translate the instruction `w` at `pc`.
pub fn lift(w: u32, pc: u64, o: &mut Vec<S>) {
    let n = o.len();
    let mut l = L { o, w };
    if one(&mut l, pc).is_none() { o.truncate(n); o.push(no(w)) }
}
fn one(l: &mut L, pc: u64) -> Option<()> {
    let w = l.w;
    let (rd, rn, rm, ra) = (w & 31, w >> 5 & 31, w >> 16 & 31, w >> 10 & 31);
    let z: u8 = if w >> 31 != 0 { 8 } else { 4 };
    let rel = |v: u32, bits: u32| pc.wrapping_add((((v as i64) << (64 - bits)) >> (64 - bits - 2)) as u64);
    // The branch family.
    if w & 0x7c00_0000 == 0x1400_0000 { let t = rel(l.f(25, 0), 26); if w >> 31 != 0 { l.o.push(S::Set(30, k(pc + 4))); l.o.push(S::Call(To::At(t))) } else { l.o.push(S::Jmp(To::At(t))) } return Some(()) }
    if w & 0xff00_0010 == 0x5400_0000 { let t = rel(l.f(23, 5), 19); l.o.push(if w & 15 >= 14 { S::Jmp(To::At(t)) } else { S::Br(cond(w & 15), t) }); return Some(()) }
    if w & 0x7e00_0000 == 0x3400_0000 { let t = rel(l.f(23, 5), 19); l.o.push(S::Br(bi(if w >> 24 & 1 != 0 { B::Ne } else { B::Eq }, z, x(rd), k(0)), t)); return Some(()) }
    if w & 0x7e00_0000 == 0x3600_0000 { let t = rel(l.f(18, 5), 14); let b = w >> 31 << 5 | w >> 19 & 31; l.o.push(S::Br(bi(if w >> 24 & 1 != 0 { B::Ne } else { B::Eq }, 8, bi(B::And, 8, x(rd), k(1 << b)), k(0)), t)); return Some(()) }
    if w & 0xfe00_0000 == 0xd600_0000 { match w >> 21 & 15 { 0 | 8 => l.o.push(S::Jmp(To::Reg(x(rn)))), 1 | 9 => { l.o.push(S::Set(TMP, x(rn))); l.o.push(S::Set(30, k(pc + 4))); l.o.push(S::Call(To::Reg(r(TMP)))) } 2 => if rn == 30 { l.o.push(S::Ret) } else { l.o.push(S::Jmp(To::Reg(x(rn)))) }, _ => return None } return Some(()) }
    // Hints, barriers and pointer signing do nothing here.
    if w & 0xffff_f01f == 0xd503_201f || w & 0xffff_f01f == 0xd503_301f { return Some(()) }
    if w & 0xfff0_0000 == 0xd530_0000 { if w & 0xffff_ffe0 == 0xd53b_d040 { l.put(rd, r(TMP + 15)); return Some(()) } if w & 0xffff_ffe0 == 0xd53b_4400 { l.put(rd, k(0)); return Some(()) } return None }
    if w & 0x1c00_0000 == 0x1000_0000 { return imm(l, pc, z, rd, rn, rm) }
    if w & 0x0a00_0000 == 0x0800_0000 { return mem(l, pc) }
    if w & 0x0e00_0000 == 0x0a00_0000 { return reg(l, z, rd, rn, rm, ra) }
    if w & 0x5e00_0000 == 0x1e00_0000 && w >> 31 == 0 && w >> 30 & 1 == 0 { return float(l, rd, rn, rm, ra) }
    if w & 0x7e00_0000 == 0x1e00_0000 { return float(l, rd, rn, rm, ra) }
    if w & 0x0e00_0000 == 0x0e00_0000 { return simd(l, rd, rn, rm) }
    None
}
/// The repeating bit patterns of logical constants.
pub fn pattern(n: u32, immr: u32, imms: u32, w: u8) -> Option<u64> {
    let len = 31 - (n << 6 | (!imms & 63)).leading_zeros().min(31);
    if len < 1 || n << 6 | (!imms & 63) == 0 { return None }
    let size = 1u32 << len; let (s, r) = (imms & (size - 1), immr & (size - 1));
    if s == size - 1 { return None }
    let m = if size == 64 { u64::MAX } else { (1 << size) - 1 };
    let e = (1u64 << (s + 1)) - 1;
    let e = if r == 0 { e } else { (e >> r | e << (size - r)) & m };
    let mut v = 0; let mut i = 0; while i < 64 { v |= e << i; i += size }
    Some(v & mask(w))
}
fn imm(l: &mut L, pc: u64, z: u8, rd: u32, rn: u32, rm: u32) -> Option<()> {
    let w = l.w;
    let sp = |n: u32| r(n as Reg);
    match w >> 23 & 7 {
        0 | 1 => { let i = ((((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3) as i64) << 43) >> 43; l.put(rd, k(if w >> 31 != 0 { (pc & !0xfff).wrapping_add((i << 12) as u64) } else { pc.wrapping_add(i as u64) })) }
        2 => {
            let c = (l.f(21, 10) as u64) << if w >> 22 & 1 != 0 { 12 } else { 0 };
            let sub = w >> 30 & 1 != 0; let a = sp(rn);
            let e = bi(if sub { B::Sub } else { B::Add }, z, a.clone(), k(c));
            if w >> 29 & 1 != 0 { l.flags(if sub { Fo::Sub } else { Fo::AddA }, z, a, k(c), k(0)); l.put(rd, e) } else { l.put_sp(rd, e) }
        }
        4 => {
            let c = pattern(w >> 22 & 1, l.f(21, 16), l.f(15, 10), z)?;
            let e = bi([B::And, B::Or, B::Xor, B::And][(w >> 29 & 3) as usize], z, x(rn), k(c));
            if w >> 29 & 3 == 3 { l.flags(Fo::LogicA, z, e.clone(), k(0), k(0)); l.put(rd, e) } else { l.put_sp(rd, e) }
        }
        5 => { let (s, c) = (l.f(22, 21) * 16, l.f(20, 5) as u64); let e = match w >> 29 & 3 { 0 => k(!(c << s) & mask(z)), 2 => k(c << s), 3 => bi(B::Or, z, bi(B::And, z, x(rd), k(!(0xffff << s))), k(c << s)), _ => return None }; l.put(rd, e) }
        6 => {
            let (op, r0, s0, bits) = (w >> 29 & 3, l.f(21, 16) as u64, l.f(15, 10) as u64, z as u64 * 8);
            if r0 >= bits || s0 >= bits { return None }
            let a = x(rn);
            let e = match op {
                0 => if r0 <= s0 { // signed: extract
                    let n = s0 - r0 + 1;
                    match (n, r0) { (8 | 16 | 32, 0) => un(U::Zx, z, un(U::Sx, n as u8 / 8, a)), _ if s0 == bits - 1 => bi(B::Sar, z, a, k(r0)), _ => bi(B::Sar, z, bi(B::Shl, z, a, k(bits - 1 - s0)), k(bits - n)) }
                } else { let n = s0 + 1; let up = bits - r0; bi(B::Sar, z, bi(B::Shl, z, a, k(bits - n)), k(bits - n - up)) },
                2 => if r0 <= s0 { let n = s0 - r0 + 1; if s0 == bits - 1 { bi(B::Shr, z, a, k(r0)) } else { bi(B::And, z, bi(B::Shr, z, a, k(r0)), k((1u64 << n) - 1)) } }
                    else { let n = s0 + 1; let up = bits - r0; if n + up == bits { bi(B::Shl, z, a, k(up)) } else { bi(B::Shl, z, bi(B::And, z, a, k((1u64 << n) - 1)), k(up)) } },
                1 => {
                    let (n, from, to) = if r0 <= s0 { (s0 - r0 + 1, r0, 0) } else { (s0 + 1, 0, bits - r0) };
                    let m = if n == 64 { u64::MAX } else { (1 << n) - 1 };
                    bi(B::Or, z, bi(B::And, z, x(rd), k(!(m << to))), bi(B::Shl, z, bi(B::And, z, bi(B::Shr, z, a, k(from)), k(m)), k(to)))
                }
                _ => return None,
            };
            l.put(rd, e)
        }
        7 => { let s = l.f(15, 10) as u64; if w >> 29 & 3 != 0 || s >= z as u64 * 8 { return None } let e = if rn == rm { bi(B::Ror, z, x(rn), k(s)) } else if s == 0 { un(U::Zx, z, x(rm)) } else { bi(B::Or, z, bi(B::Shr, z, x(rm), k(s)), bi(B::Shl, z, x(rn), k(z as u64 * 8 - s))) }; l.put(rd, e) }
        _ => return None,
    }
    Some(())
}
fn shifted(l: &L, z: u8, rm: u32) -> Option<E> {
    let (t, n) = (l.w >> 22 & 3, l.f(15, 10) as u64);
    if n >= z as u64 * 8 { return None }
    Some(if n == 0 { x(rm) } else { bi([B::Shl, B::Shr, B::Sar, B::Ror][t as usize], z, x(rm), k(n)) })
}
/// A register narrowed, extended and shifted, as addresses and some additions use it.
fn extend(rm: u32, how: u32, sh: u64) -> E { let n = 1u8 << (how & 3); let e = if how & 3 == 3 { x(rm) } else if how & 4 != 0 { un(U::Sx, n, x(rm)) } else { un(U::Zx, n, x(rm)) }; bi(B::Shl, 8, e, k(sh)) }
fn reg(l: &mut L, z: u8, rd: u32, rn: u32, rm: u32, ra: u32) -> Option<()> {
    let w = l.w;
    let s = w >> 29 & 1 != 0;
    if w & 0x1f00_0000 == 0x0a00_0000 {
        let b = shifted(l, z, rm)?; let b = if w >> 21 & 1 != 0 { un(U::Not, z, b) } else { b };
        let e = bi([B::And, B::Or, B::Xor, B::And][(w >> 29 & 3) as usize], z, x(rn), b);
        let e = un(U::Zx, z, e);
        if w >> 29 & 3 == 3 { l.flags(Fo::LogicA, z, e.clone(), k(0), k(0)) }
        l.put(rd, e);
        return Some(());
    }
    if w & 0x1f00_0000 == 0x0b00_0000 {
        let (a, b, wide) = if w >> 21 & 1 != 0 { let n = l.f(12, 10) as u64; if n > 4 { return None } (r(rn as Reg), un(U::Zx, z, extend(rm, l.f(15, 13), n)), true) } else { if w >> 22 & 3 == 3 { return None } (x(rn), shifted(l, z, rm)?, false) };
        let sub = w >> 30 & 1 != 0;
        let e = bi(if sub { B::Sub } else { B::Add }, z, a.clone(), b.clone());
        if s { l.flags(if sub { Fo::Sub } else { Fo::AddA }, z, a, b, k(0)); l.put(rd, e) } else if wide { l.put_sp(rd, e) } else { l.put(rd, e) }
        return Some(());
    }
    if w & 0x1f00_0000 == 0x1b00_0000 {
        let (a, b) = (x(rn), x(rm)); let neg = w >> 15 & 1 != 0;
        let (sa, sb) = (|e: E| un(U::Sx, 4, e), |e: E| un(U::Zx, 4, e));
        let p = match l.f(23, 21) { 0 => bi(B::Mul, z, a, b), 1 => bi(B::Mul, 8, sa(a), sa(b)), 5 => bi(B::Mul, 8, sb(a), sb(b)), 2 => { l.put(rd, bi(B::MulHS, 8, a, b)); return Some(()) } 6 => { l.put(rd, bi(B::MulHU, 8, a, b)); return Some(()) } _ => return None };
        let z = if l.f(23, 21) == 0 { z } else { 8 };
        l.put(rd, if ra == 31 { if neg { un(U::Neg, z, p) } else { p } } else { bi(if neg { B::Sub } else { B::Add }, z, x(ra), p) });
        return Some(());
    }
    match w >> 21 & 0xff {
        0xd0 => { // with carry
            if ra != 0 { return None }
            let c = E::Cc(C::Ae, 0); let sub = w >> 30 & 1 != 0;
            // a - b - !carry is a + ~b + carry.
            let b = if sub { un(U::Not, z, x(rm)) } else { x(rm) };
            let e = bi(B::Add, z, bi(B::Add, z, x(rn), b.clone()), c.clone());
            if s { let e = e; l.o.push(S::Set(TMP, e)); l.flags(Fo::AdcA, z, x(rn), b, c); l.put(rd, r(TMP)) } else { l.put(rd, e) }
        }
        0xd2 => { // compare if
            let c = cond(l.f(15, 12)); let b = if w >> 11 & 1 != 0 { k(rm as u64) } else { x(rm) }; let sub = w >> 30 & 1 != 0;
            let n = (w & 15) as u64 ^ 2;
            l.o.push(S::If(ir::not(c.clone()), vec![S::Set(TMP + 1, k(1))])); l.o.insert(l.o.len() - 1, S::Set(TMP + 1, k(0)));
            l.o.push(S::If(ir::not(r(TMP + 1)), vec![S::Fl(0, Box::new(Fl { op: if sub { Fo::Sub } else { Fo::AddA }, w: z, a: x(rn), b, c: k(0) }))]));
            l.o.push(S::If(r(TMP + 1), vec![S::Fl(0, Box::new(Fl { op: Fo::Bits, w: z, a: k(n), b: k(0), c: k(0) }))]));
        }
        0xd4 => { // choose
            if s { return None }
            let (inv, inc) = (w >> 30 & 1 != 0, w >> 10 & 1 != 0); if w >> 11 & 1 != 0 { return None }
            let mut b = un(U::Zx, z, x(rm));
            if inv { b = un(U::Not, z, b) } if inc { b = bi(B::Add, z, b, k(1)); if inv && let E::Bi(_, _, p, _) = &b && let E::Un(U::Not, _, q) = &**p { b = un(U::Neg, z, (**q).clone()) } }
            if rn == 31 && rm == 31 && inc && !inv { l.put(rd, ir::not(cond(l.f(15, 12)))); return Some(()) }
            l.put(rd, sel(cond(l.f(15, 12)), un(U::Zx, z, x(rn)), b))
        }
        0xd6 if w >> 30 & 1 != 0 => { // one input
            if rm != 0 { return None }
            let a = x(rn);
            let e = match ra {
                0 => un(U::Rbit, z, a), 1 => { let m = if z == 8 { 0x00ff_00ff_00ff_00ff } else { 0x00ff_00ff }; bi(B::Or, z, bi(B::And, z, bi(B::Shr, z, a.clone(), k(8)), k(m)), bi(B::And, z, bi(B::Shl, z, a, k(8)), k(!m & mask(z)))) }
                2 if z == 4 => un(U::Bswap, 4, a), 2 => bi(B::Or, 8, un(U::Bswap, 4, a.clone()), bi(B::Shl, 8, un(U::Bswap, 4, bi(B::Shr, 8, a, k(32))), k(32))), 3 if z == 8 => un(U::Bswap, 8, a),
                4 => un(U::Clz, z, a), 5 => bi(B::Sub, z, un(U::Clz, z, bi(B::Xor, z, a.clone(), bi(B::Sar, z, a, k(z as u64 * 8 - 1)))), k(1)),
                _ => return None,
            };
            l.put(rd, e)
        }
        0xd6 => { // two inputs
            if s { return None }
            let sh = || bi(B::And, 8, x(rm), k(z as u64 * 8 - 1));
            let e = match ra { 2 => bi(B::DivU, z, x(rn), x(rm)), 3 => bi(B::DivS, z, x(rn), x(rm)), 8 => bi(B::Shl, z, x(rn), sh()), 9 => bi(B::Shr, z, x(rn), sh()), 10 => bi(B::Sar, z, x(rn), sh()), 11 => bi(B::Ror, z, x(rn), sh()),
                16..=23 => E::Name(format!("crc32{}{}", if ra & 4 != 0 { "c" } else { "" }, ["b", "h", "w", "x"][ra as usize & 3]), vec![x(rn), x(rm)]), _ => return None };
            l.put(rd, e)
        }
        _ => return None,
    }
    Some(())
}
fn mem(l: &mut L, pc: u64) -> Option<()> {
    let w = l.w;
    let (rt, rn, rt2, rm) = (w & 31, w >> 5 & 31, w >> 10 & 31, w >> 16 & 31);
    let vecs = w >> 26 & 1 != 0;
    let base = || r(rn as Reg);
    let add = |c: i64| bi(B::Add, 8, r(rn as Reg), k(c as u64));
    let sz = w >> 30;
    // One value between memory and a register.
    let load = |l: &mut L, a: E, t: u32, n: u8, how: u32| if vecs { if n == 16 { l.o.push(S::Set(TMP + 2, a)); l.o.push(S::Set(FP + t as Reg, ld(r(TMP + 2), 8))); l.o.push(S::Set(FP + HI + t as Reg, ld(bi(B::Add, 8, r(TMP + 2), k(8)), 8))) } else { l.fp(t, ld(a, n)) } } else { let e = ld(a, n); l.put(t, match how { 0 => e, 1 => un(U::Sx, n, e), _ => un(U::Zx, 4, un(U::Sx, n, e)) }) };
    let store = |l: &mut L, a: E, t: u32, n: u8| if vecs { if n == 16 { l.o.push(S::Set(TMP + 2, a)); l.o.push(S::St(r(TMP + 2), r(FP + t as Reg), 8)); l.o.push(S::St(bi(B::Add, 8, r(TMP + 2), k(8)), r(FP + HI + t as Reg), 8)) } else { l.o.push(S::St(a, r(FP + t as Reg), n)) } } else { l.o.push(S::St(a, x(t), n)) };
    if w & 0x3b00_0000 == 0x1800_0000 { // literal
        let a = k(pc.wrapping_add(((((w >> 5 & 0x7ffff) as i64) << 45) >> 43) as u64));
        if vecs { load(l, a, rt, 4 << sz, 0) } else { match sz { 0 => load(l, a, rt, 4, 0), 1 => load(l, a, rt, 8, 0), 2 => load(l, a, rt, 4, 1), _ => {} } }
        return Some(());
    }
    if w & 0x3a00_0000 == 0x2800_0000 { // pairs
        let (mode, is_load) = (w >> 23 & 3, w >> 22 & 1 != 0);
        let (n, how) = if vecs { if sz == 3 { return None } (4u8 << sz, 0) } else { match sz { 0 => (4, 0), 1 if is_load => (4, 1), 2 => (8, 0), _ => return None } };
        let c = ((((w >> 15 & 127) as i64) << 57) >> 57) * n as i64;
        let a = if mode == 1 { base() } else { add(c) };
        l.o.push(S::Set(TMP, a));
        let (a, b) = (r(TMP), bi(B::Add, 8, r(TMP), k(n as u64)));
        if is_load { load(l, a, rt, n, how); load(l, b, rt2, n, how) } else { store(l, a, rt, n); store(l, b, rt2, n) }
        if mode == 1 || mode == 3 { l.put_sp(rn, add(c)) }
        return Some(());
    }
    if w & 0x3f00_0000 == 0x0800_0000 { // exclusive and ordered: ordinary here, where nothing runs at the same time
        let n = 1u8 << sz; let (o2, is_load, o1) = (w >> 23 & 1, w >> 22 & 1 != 0, w >> 21 & 1);
        if o2 == 1 && o1 == 1 { // compare and swap
            l.o.push(S::Set(TMP, base())); l.o.push(S::Set(TMP + 1, ld(r(TMP), n)));
            l.o.push(S::If(bi(B::Eq, n, r(TMP + 1), x(rm)), vec![S::St(r(TMP), x(rt), n)])); l.put(rm, r(TMP + 1));
            return Some(());
        }
        if o1 == 1 { if sz < 2 { return None } l.o.push(S::Set(TMP, base())); let b = bi(B::Add, 8, r(TMP), k(n as u64)); if is_load { load(l, r(TMP), rt, n, 0); load(l, b, rt2, n, 0) } else { store(l, r(TMP), rt, n); store(l, b, rt2, n); l.put(rm, k(0)) } return Some(()) }
        if is_load { load(l, base(), rt, n, 0) } else { store(l, base(), rt, n); if o2 == 0 { l.put(rm, k(0)) } }
        return Some(());
    }
    if w & 0x3a00_0000 == 0x3800_0000 {
        let opc = w >> 22 & 3;
        let (n, is_load, how) = if vecs { if opc & 2 != 0 { if sz != 0 { return None } (16u8, opc & 1 != 0, 0) } else { (1u8 << sz, opc & 1 != 0, 0) } } else { if sz == 3 && opc == 2 { return Some(()) } if sz == 3 && opc == 3 || sz == 2 && opc == 3 { return None } (1u8 << sz, opc != 0, match opc { 2 => 1, 3 => 2, _ => 0 }) };
        if w >> 24 & 1 != 0 { let a = add(l.f(21, 10) as i64 * n as i64); if is_load { load(l, a, rt, n, how) } else { store(l, a, rt, n) } return Some(()) }
        if w >> 21 & 1 == 0 {
            let c = ((l.f(20, 12) as i64) << 55) >> 55;
            match w >> 10 & 3 {
                0 | 2 => { let a = add(c); if is_load { load(l, a, rt, n, how) } else { store(l, a, rt, n) } }
                m => { l.o.push(S::Set(TMP, if m == 3 { add(c) } else { base() })); if !is_load { store(l, r(TMP), rt, n) } l.put_sp(rn, add(c)); if is_load { load(l, r(TMP), rt, n, how) } }
            }
            return Some(());
        }
        match w >> 10 & 3 {
            2 => { let h = l.f(15, 13); if h & 2 == 0 { return None } let a = bi(B::Add, 8, base(), extend(rm, h, if w >> 12 & 1 != 0 { n.trailing_zeros() as u64 } else { 0 })); if is_load { load(l, a, rt, n, how) } else { store(l, a, rt, n) } }
            0 if !vecs => { // read, change, write back
                let n = 1u8 << sz; let old = r(TMP + 1); let v = x(rm);
                l.o.push(S::Set(TMP, base())); l.o.push(S::Set(TMP + 1, ld(r(TMP), n)));
                if w >> 15 & 1 != 0 { if l.f(14, 12) == 4 { l.put(rt, old); return Some(()) } if l.f(14, 12) != 0 { return None } l.o.push(S::St(r(TMP), v, n)); l.put(rt, old); return Some(()) }
                let e = match l.f(14, 12) { 0 => bi(B::Add, n, old.clone(), v), 1 => bi(B::And, n, old.clone(), un(U::Not, n, v)), 2 => bi(B::Xor, n, old.clone(), v), 3 => bi(B::Or, n, old.clone(), v), 4 => sel(bi(B::LtS, n, v.clone(), old.clone()), old.clone(), v), 5 => sel(bi(B::LtS, n, old.clone(), v.clone()), old.clone(), v), 6 => sel(bi(B::LtU, n, v.clone(), old.clone()), old.clone(), v), _ => sel(bi(B::LtU, n, old.clone(), v.clone()), old.clone(), v) };
                l.o.push(S::St(r(TMP), e, n)); l.put(rt, old)
            }
            _ => return None,
        }
        return Some(());
    }
    if w & 0xbe00_0000 == 0x0c00_0000 { return structs(l, rt, rn, rm) }
    None
}
/// ld1 to ld4 and st1 to st4.
fn structs(l: &mut L, rt: u32, rn: u32, rm: u32) -> Option<()> {
    let w = l.w;
    let (q, is_load, post) = (w >> 30 & 1, w >> 22 & 1 != 0, w >> 23 & 1 != 0);
    let n = 8u64 << q;
    l.o.push(S::Set(TMP, r(rn as Reg)));
    let at = |o: u64| bi(B::Add, 8, r(TMP), k(o));
    let lane = |t: u32, i: u64, w: u8| { let b = i * w as u64; (FP + if b >= 8 { HI } else { 0 } + (t & 31) as Reg, (b % 8) * 8) };
    let total;
    // Whole element moves, one at a time: slow but plainly right.
    let mv = |l: &mut L, t: u32, i: u64, w: u8, a: E| { let (g, s) = lane(t, i, w); if is_load { let e = ld(a, w); l.o.push(S::Set(g, if w == 8 { e } else { bi(B::Or, 8, bi(B::And, 8, r(g), k(!(mask(w) << s))), bi(B::Shl, 8, e, k(s))) })) } else { l.o.push(S::St(a, bi(B::Shr, 8, r(g), k(s)), w)) } };
    if w >> 24 & 1 == 0 {
        let (regs, group) = match l.f(15, 12) { 0 => (4, 4), 2 => (4, 1), 4 => (3, 3), 6 => (3, 1), 7 => (1, 1), 8 => (2, 2), 10 => (2, 1), _ => return None };
        let e = 1u8 << l.f(11, 10);
        total = regs * n;
        if group == 1 { for g in 0..regs { for h in 0..=q as u64 { mv(l, rt + g as u32, h, 8, at(g * n + h * 8)) } } }
        else { for i in 0..n / e as u64 { for g in 0..regs { mv(l, rt + g as u32, i, e, at((i * regs + g) * e as u64)) } } }
        if is_load && q == 0 { for g in 0..regs { l.o.push(S::Set(FP + HI + ((rt + g as u32) & 31) as Reg, k(0))) } }
    } else {
        let regs = (w >> 21 & 1 | (w >> 13 & 1) << 1) as u64 + 1;
        let (op, s, size) = (l.f(15, 14), w >> 12 & 1, l.f(11, 10));
        if op == 3 { // the same element everywhere
            if !is_load { return None }
            let e = 1u8 << size; total = regs * e as u64;
            for g in 0..regs { let t = (rt + g as u32) & 31; l.o.push(S::Set(FP + t as Reg, ld(at(g * e as u64), e))); l.vec(Vf::Dup, e, n as u8, t, t, 99, 0) }
        } else {
            let i = q << 3 | s << 2 | size;
            let (e, i) = match op { 0 => (1, i), 1 => (2, i >> 1), _ => if size & 1 == 0 { (4, i >> 2) } else { (8, i >> 3) } };
            total = regs * e as u64;
            for g in 0..regs { mv(l, rt + g as u32, i as u64, e, at(g * e as u64)) }
        }
    }
    if post { let by = if rm == 31 { k(total) } else { x(rm) }; l.o.push(S::Set(rn as Reg, bi(B::Add, 8, r(TMP), by))) }
    Some(())
}
pub fn fimm(i: u32, w: u8) -> u64 {
    let (s, e, m) = ((i >> 7) as u64, i >> 4 & 7, (i & 15) as f64);
    let v = (1.0 + m / 16.0) * 2f64.powi(((e ^ 4) as i32) - 3);
    let v = if s != 0 { -v } else { v };
    if w == 4 { (v as f32).to_bits() as u64 } else { v.to_bits() }
}
fn float(l: &mut L, rd: u32, rn: u32, rm: u32, ra: u32) -> Option<()> {
    let w = l.w;
    let ty = w >> 22 & 3; let z = [4u8, 8, 16, 2][ty as usize];
    let gz: u8 = if w >> 31 != 0 { 8 } else { 4 };
    if w & 0x0100_0000 != 0 { // multiply and add
        if z != 4 && z != 8 { return None }
        let (a, b, c) = (v(rn, z), v(rm, z), v(ra, z)); let (o1, o0) = (w >> 21 & 1, w >> 15 & 1);
        let a = if o0 != o1 { un(U::FNeg, z, a) } else { a }; let c = if o1 != 0 { un(U::FNeg, z, c) } else { c };
        l.fp(rd, E::Fma(z, Box::new([a, b, c]))); return Some(());
    }
    if w >> 21 & 1 == 0 { // fixed point
        let s = 64 - l.f(15, 10) as i32; let c = 2f64.powi(s); let c = k(if z == 4 { (c as f32).to_bits() as u64 } else { c.to_bits() });
        match l.f(20, 16) { 2 => l.fp(rd, bi(B::FDiv, z, un(U::SF(z), gz, x(rn)), c)), 3 => l.fp(rd, bi(B::FDiv, z, un(U::UF(z), gz, x(rn)), c)), 24 => l.put(rd, un(U::FS(gz), z, bi(B::FMul, z, v(rn, z), c))), 25 => l.put(rd, un(U::FU(gz), z, bi(B::FMul, z, v(rn, z), c))), _ => return None }
        return Some(());
    }
    if l.f(15, 10) == 0 { // to and from general registers
        let (mode, op) = (l.f(20, 19), l.f(18, 16));
        match (mode, op) {
            (0, 7) => { if z == 2 { return None } l.fp(rd, un(U::Zx, z, x(rn))) } (0, 6) => { if z == 2 { return None } l.put(rd, v(rn, z)) }
            (1, 7) if z == 16 => l.o.push(S::Set(FP + HI + rd as Reg, x(rn))), (1, 6) if z == 16 => l.put(rd, r(FP + HI + rn as Reg)),
            _ if z != 4 && z != 8 => return None,
            (0, 2) => l.fp(rd, un(U::SF(z), gz, x(rn))), (0, 3) => l.fp(rd, un(U::UF(z), gz, x(rn))),
            (m, 0 | 1 | 4 | 5) => { if op >= 4 && m != 0 { return None } let a = v(rn, z); let a = if op >= 4 { un(U::FAway, z, a) } else { match m { 0 => un(U::FNear, z, a), 1 => un(U::FCeil, z, a), 2 => un(U::FFloor, z, a), _ => a } }; l.put(rd, un(if op & 1 == 0 { U::FS(gz) } else { U::FU(gz) }, z, a)) }
            _ => return None,
        }
        return Some(());
    }
    if w >> 31 != 0 { return None }
    if z != 4 && z != 8 && !(l.f(14, 10) == 16 && z == 2) { return None }
    match l.f(11, 10) {
        2 => { let (a, b) = (v(rn, z), v(rm, z)); let e = match l.f(15, 12) { 0 => bi(B::FMul, z, a, b), 1 => bi(B::FDiv, z, a, b), 2 => bi(B::FAdd, z, a, b), 3 => bi(B::FSub, z, a, b), 4 => bi(B::FMax, z, a, b), 5 => bi(B::FMin, z, a, b), 6 => bi(B::FMaxN, z, a, b), 7 => bi(B::FMinN, z, a, b), 8 => un(U::FNeg, z, bi(B::FMul, z, a, b)), _ => return None }; l.fp(rd, e) }
        3 => l.fp(rd, sel(cond(l.f(15, 12)), v(rn, z), v(rm, z))),
        1 => { let n = (w & 15) as u64 ^ 2; let (a, b) = (v(rn, z), v(rm, z)); l.o.push(S::Set(TMP + 1, cond(l.f(15, 12)))); l.o.push(S::If(r(TMP + 1), vec![S::Fl(0, Box::new(Fl { op: Fo::FCmpA, w: z, a, b, c: k(0) }))])); l.o.push(S::If(ir::not(r(TMP + 1)), vec![S::Fl(0, Box::new(Fl { op: Fo::Bits, w: z, a: k(n), b: k(0), c: k(0) }))])) }
        _ if l.f(12, 10) == 4 => l.fp(rd, k(fimm(l.f(20, 13), z))),
        _ if l.f(13, 10) == 8 => { let b = if w >> 3 & 1 != 0 { k(0) } else { v(rm, z) }; l.flags(Fo::FCmpA, z, v(rn, z), b, k(0)) }
        _ if l.f(14, 10) == 16 => {
            let a = v(rn, z);
            let e = match l.f(20, 15) { 0 => a, 1 => un(U::FAbs, z, a), 2 => un(U::FNeg, z, a), 3 => un(U::FSqrt, z, a), 4 => un(U::FF(4), z, a), 5 => un(U::FF(8), z, a), 8 | 14 | 15 => un(U::FNear, z, a), 9 => un(U::FCeil, z, a), 10 => un(U::FFloor, z, a), 11 => un(U::FTrunc, z, a), 12 => un(U::FAway, z, a), _ => return None };
            l.fp(rd, e)
        }
        _ => return None,
    }
    Some(())
}
fn simd(l: &mut L, rd: u32, rn: u32, rm: u32) -> Option<()> {
    use Vf::*;
    let w = l.w;
    let scalar = w >> 28 & 1 != 0; let (q, u, size) = (w >> 30 & 1, w >> 29 & 1 != 0, w >> 22 & 3);
    if w >> 31 != 0 { return None }
    let e = 1u8 << size; let n = if scalar { e } else { 8u8 << q };
    let up = if scalar { 0 } else { q as u64 };
    let fe = if size & 1 != 0 { 8u8 } else { 4 }; let fnn = if scalar { fe } else { n };
    let hi = (up) << 63;
    if !scalar && w >> 31 == 0 && w & 0x1f00_0000 == 0x0e00_0000 || scalar && w & 0x1f00_0000 == 0x1e00_0000 {
        if w & 0x0020_0400 == 0x0020_0400 { // three alike
            let op = l.f(15, 11);
            if e == 8 && n == 8 && !scalar && op != 3 { return None }
            if op >= 24 { let h = size >> 1; let o = match (op, u, h) { (24, false, 0) => FMaxN, (24, false, 1) => FMinN, (25, false, 0) => FMla, (25, false, 1) => FMls, (26, false, 0) => FAdd, (26, false, 1) => FSub, (26, true, 0) => FAddP, (26, true, 1) => FAbd, (27, _, 0) => FMul, (28, false, 0) => FEq, (28, true, 0) => FGe, (28, true, 1) => FGt, (30, false, 0) => FMax, (30, false, 1) => FMin, (31, true, 0) => FDiv, _ => return None }; l.vec(o, fe, fnn, rd, rn, rm, 0); return Some(()) }
            if op == 3 { let o = match (u, size) { (false, 0) => And, (false, 1) => Bic, (false, 2) => Or, (false, _) => Orn, (true, 0) => Eor, (true, 1) => Bsl, (true, 2) => Bit, _ => Bif }; l.vec(o, 1, n, rd, rn, rm, 0); return Some(()) }
            let s = !u;
            let o = match op { 0 => HAdd(s), 1 => QAdd(s), 2 => RHAdd(s), 5 => QSub(s), 6 => Gt(s), 7 => Ge(s), 8 => Shl(s), 12 => Max(s), 13 => Min(s), 14 => Abd(s), 15 => Aba(s), 16 => if u { Sub } else { Add }, 17 => if u { Eq } else { Tst }, 18 => if u { Mls } else { Mla }, 19 => if u { Pmul } else { Mul }, 20 => MaxP(s), 21 => MinP(s), 23 if !u => AddP, _ => return None };
            l.vec(o, e, n, rd, rn, rm, 0);
            return Some(());
        }
        if w & 0x003e_0c00 == 0x0020_0800 { // one input
            let op = l.f(16, 12);
            if size >= 2 || matches!(op, 22 | 23 | 26 | 27 | 28 | 29) { let o = match (op, u, size >> 1) {
                (12, false, 1) => Some(FGt0), (12, true, 1) => Some(FGe0), (13, false, 1) => Some(FEq0), (13, true, 1) => Some(FLe0), (14, false, 1) => Some(FLt0), (15, false, 1) => Some(FAbs), (15, true, 1) => Some(FNeg), (31, true, 1) => Some(FSqrt), (27, false, 1) => Some(CvtFS), (27, true, 1) => Some(CvtFU), (29, false, 0) => Some(CvtSF), (29, true, 0) => Some(CvtUF),
                (22, false, 0) if size == 1 => { l.vec(CvtN, 4, 8, rd, rn, 99, hi); return Some(()) } (23, false, 0) if size == 1 => { l.vec(CvtL, 4, 16, rd, rn, 99, up); return Some(()) } _ => None };
                if let Some(o) = o {
                    // On a single number these are ordinary conversions.
                    if scalar && let Some(c) = match o { CvtSF => Some(U::SF(fe)), CvtUF => Some(U::UF(fe)), CvtFS => Some(U::FS(fe)), CvtFU => Some(U::FU(fe)), _ => None } { let x = r(FP + rn as Reg); let e = un(c, fe, if fe == 4 { un(U::Zx, 4, x) } else { x }); l.o.push(S::Set(FP + rd as Reg, if fe == 4 { un(U::Zx, 4, e) } else { e })); l.o.push(S::Set(FP + HI + rd as Reg, k(0))); return Some(()) }
                    l.vec(o, fe, fnn, rd, rn, 99, 0); return Some(()) } if matches!(op, 22 | 23 | 26 | 27 | 28 | 29) { return None } }
            let s = !u;
            let o = match op { 0 if u => Rev(4), 0 => Rev(8), 1 if !u => Rev(2), 2 => AddLP(s), 6 => AdaLP(s), 4 if u => Clz, 4 => Cls, 5 if !u => Cnt, 5 if size == 0 => Not, 5 => { l.vec(Rbit, 1, n, rd, rn, 99, 0); return Some(()) } 8 if u => Ge0, 8 => Gt0, 9 if u => Le0, 9 => Eq0, 10 if !u => Lt0, 11 if u => Neg, 11 => Abs,
                18 | 20 => { let o = if op == 18 { if u { QXtun } else { Xtn } } else { QXtn(s) }; l.vec(o, e, 8, rd, rn, 99, hi); return Some(()) } 19 if u => { l.vec(Shll, e, 16, rd, rn, 99, up); return Some(()) } _ => return None };
            if let Rev(g) = o && g <= e { return None }
            l.vec(o, e, n, rd, rn, 99, 0);
            return Some(());
        }
        if w & 0x003e_0c00 == 0x0030_0800 { // across, and scalar pairs
            let op = l.f(16, 12); let s = !u;
            if scalar { match (op, u) { (27, false) if size == 3 => { l.vec(AddP, 8, 8, rd, rn, rn, 0); return Some(()) } (13, true) if size < 2 => { l.vec(FAddP, fe, fe * 2, rd, rn, rn, 1); return Some(()) } _ => return None } }
            let o = match op { 3 => AddLV(s), 10 => MaxV(s), 26 => MinV(s), 27 if !u => AddV, _ => return None };
            l.vec(o, e, n, rd, rn, 99, 0);
            return Some(());
        }
        if w & 0x0020_0c00 == 0x0020_0000 { // three unlike
            if scalar { return None }
            let s = !u;
            let o = match l.f(15, 12) { 0 => AddL(s), 1 => AddW(s), 2 => SubL(s), 3 => SubW(s), 4 if s => AddHn, 5 => AbaL(s), 6 if s => SubHn, 7 => AbdL(s), 8 => MlaL(s), 10 => MlsL(s), 12 => MulL(s), _ => return None };
            l.vec(o, e, 16, rd, rn, rm, if matches!(o, AddHn | SubHn) { hi } else { up });
            return Some(());
        }
        if w & 0x00e0_8400 == 0x0000_0400 { // copy
            let i5 = l.f(20, 16); let e = 1u8 << i5.trailing_zeros().min(3); let i = i5 >> (e.trailing_zeros() + 1); let n = if scalar { e } else { n };
            if u { let j = l.f(14, 11) >> e.trailing_zeros(); l.vec(Ins(i as u8), e, 16, rd, rn, 99, j as u64); return Some(()) }
            let lane = |g: u32| { let b = i * e as u32; bi(B::Shr, 8, r(FP + if b >= 8 { HI } else { 0 } + g as Reg), k((b % 8 * 8) as u64)) };
            match l.f(14, 11) {
                0 => l.vec(Dup, e, n, rd, rn, 99, i as u64),
                1 => { l.o.push(S::Set(FP + rd as Reg, x(rn))); l.vec(Dup, e, n, rd, rd, 99, 0) }
                3 => { let b = i * e as u32; let g = FP + if b >= 8 { HI } else { 0 } + rd as Reg; let s = (b % 8 * 8) as u64; l.o.push(S::Set(g, if e == 8 { x(rn) } else { bi(B::Or, 8, bi(B::And, 8, r(g), k(!(mask(e) << s))), bi(B::Shl, 8, un(U::Zx, e, x(rn)), k(s))) })) }
                5 => { let v = un(U::Sx, e, lane(rn)); l.put(rd, if q == 0 { un(U::Zx, 4, v) } else { v }) }
                7 => { let v = un(U::Zx, e, lane(rn)); l.put(rd, v) }
                _ => return None,
            }
            return Some(());
        }
        if scalar { return None }
        if w & 0x2020_8c00 == 0x0000_0800 { let o = match l.f(14, 12) { 1 => Uzp1, 2 => Trn1, 3 => Zip1, 5 => Uzp2, 6 => Trn2, 7 => Zip2, _ => return None }; l.vec(o, e, n, rd, rn, rm, 0); return Some(()) }
        if w & 0x3fe0_8400 == 0x2e00_0000 { l.vec(Ext, 1, n, rd, rn, rm, l.f(14, 11) as u64); return Some(()) }
        if w & 0x3fe0_8c00 == 0x0e00_0000 { let c = l.f(14, 13) as u8 + 1; l.vec(if w >> 12 & 1 != 0 { Tbx(c) } else { Tbl(c) }, 1, n, rd, rn, rm, 0); return Some(()) }
        return None;
    }
    if w >> 10 & 1 != 0 && w >> 23 & 1 == 0 {
        let immh = l.f(22, 19);
        if immh == 0 { // constants
            if scalar { return None }
            let (c, op) = (l.f(15, 12), u); let i = (l.f(18, 16) << 5 | l.f(9, 5)) as u64;
            let (v, how) = match c {
                0..=7 => { let x = i << (8 * (c >> 1)); (x | x << 32, if c & 1 != 0 { 1 } else { 0 }) } 8..=11 => { let x = i << (8 * (c >> 1 & 1)); (x * 0x0001_0001_0001_0001, c & 1) }
                12 | 13 => { let x = if c == 12 { i << 8 | 0xff } else { i << 16 | 0xffff }; (x | x << 32, 0) }
                14 if !op => (i * 0x0101_0101_0101_0101, 2), 14 => ((0..8).fold(0, |v, b| if i >> b & 1 != 0 { v | 0xffu64 << (b * 8) } else { v }), 2),
                _ => if op { (fimm(i as u32, 8), 2) } else { let x = fimm(i as u32, 4); (x | x << 32, 2) },
            };
            let (lo, h) = (FP + rd as Reg, FP + HI + rd as Reg);
            let half = |g: Reg| match (how, op) { (1, false) => bi(B::Or, 8, r(g), k(v)), (1, true) => bi(B::And, 8, r(g), k(!v)), (0, true) => k(!v), _ => k(v) };
            let (a, b) = (half(lo), if q != 0 { half(h) } else { k(0) });
            l.o.push(S::Set(lo, a)); l.o.push(S::Set(h, b));
            return Some(());
        }
        let e = 1u8 << (31 - immh.leading_zeros()); let bits = e as u64 * 8; let i = l.f(22, 16) as u64; let s = !u;
        let n = if scalar { e } else { n };
        let (right, left) = (bits * 2 - i, i - bits);
        match l.f(15, 11) {
            0 => l.vec(ShrI(s), e, n, rd, rn, 99, right), 2 => l.vec(SraI(s), e, n, rd, rn, 99, right), 4 => l.vec(RShrI(s), e, n, rd, rn, 99, right), 6 => l.vec(RSraI(s), e, n, rd, rn, 99, right), 8 if u => l.vec(Sri, e, n, rd, rn, 99, right),
            10 => l.vec(if u { Sli } else { ShlI }, e, n, rd, rn, 99, left),
            16 => l.vec(if u { QShrun } else { Shrn }, e, 8, rd, rn, 99, right | hi), 17 if !u => l.vec(RShrn, e, 8, rd, rn, 99, right | hi), 18 => l.vec(QShrn(s), e, 8, rd, rn, 99, right | hi),
            20 => l.vec(ShllI(s), e, 16, rd, rn, 99, left | hi), _ => return None,
        }
        return Some(());
    }
    if w >> 10 & 1 == 0 { // by one element
        let (h, lb, m) = (w >> 11 & 1, w >> 21 & 1, w >> 20 & 1); let s = !u;
        let op = l.f(15, 12);
        let isf = matches!(op, 1 | 5 | 9) && size >= 2;
        let (e, i, g) = if isf { if size == 2 { (4u8, h << 1 | lb, rm) } else { (8, h, rm) } } else { match size { 1 => (2, h << 2 | lb << 1 | m, rm & 15), 2 => (4, h << 1 | lb, rm), _ => return None } };
        let n = if scalar { e } else { n };
        let o = match (op, u) { (0, true) => Mla, (4, true) => Mls, (8, false) => Mul, (1, false) if isf => FMla, (5, false) if isf => FMls, (9, false) if isf => FMul, (2, _) => MlaL(s), (6, _) => MlsL(s), (10, _) => MulL(s), _ => return None };
        // Scratch vector 99 in the low bank holds the repeated element.
        l.o.push(S::Vec(Box::new(Vo { op: Dup, w: e, n: 16, d: 200, a: g as Reg, b: NONE, imm: i as u64 })));
        let long = matches!(o, MlaL(_) | MlsL(_) | MulL(_));
        if long && scalar { return None }
        l.o.push(S::Vec(Box::new(Vo { op: o, w: e, n: if long { 16 } else { n }, d: rd as Reg, a: rn as Reg, b: 200, imm: if long { up } else { 0 } })));
        return Some(());
    }
    None
}
