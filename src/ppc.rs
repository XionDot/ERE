//! PowerPC instructions (32 and 64 bit) in the common language.
use crate::ir::{self, *};

pub const LR: Reg = 112; pub const CTR: Reg = 113; const CA: Reg = 114; const VRS: Reg = 115;
fn x(n: u32) -> E { r(n as Reg) }
/// In an address, register 0 means zero.
fn z0(n: u32) -> E { if n == 0 { k(0) } else { x(n) } }
fn fr(n: u32) -> E { r(FP + n as Reg) }
/// Half 0 or 1 of vector-scalar register `n`. The first 32 begin with the float registers.
fn vs(n: u32, h: Reg) -> Reg { if n < 32 { FP + n as Reg + h * HI } else { 128 + (n - 32) as Reg + h * 32 } }
struct L<'a> { o: &'a mut Vec<S>, z: u8, be: bool }
impl L<'_> {
    fn put(&mut self, d: u32, e: E) { self.o.push(S::Set(d as Reg, e)) }
    fn fp(&mut self, d: u32, e: E) { self.o.push(S::Set(FP + d as Reg, e)) }
    fn fl(&mut self, cr: u32, op: Fo, w: u8, a: E, b: E) { self.o.push(S::Fl(cr as u8, Box::new(Fl { op, w, a, b, c: k(0) }))) }
    /// Store a result, and compare it with zero if asked.
    fn rc(&mut self, d: u32, e: E, rc: bool) { self.put(d, e); if rc { let z = self.z; self.fl(0, Fo::CmpS, z, x(d), k(0)) } }
    fn add(&self, a: E, i: i64) -> E { bi(B::Add, self.z, a, k(i as u64 & mask(self.z))) }
    /// a + b + c, keeping the carry.
    fn carry(&mut self, d: u32, a: E, b: E, c: E, rc: bool) {
        let z = self.z;
        self.o.push(S::Set(TMP, a)); self.o.push(S::Set(TMP + 1, b)); self.o.push(S::Set(TMP + 2, c));
        let (a, b, c) = (r(TMP), r(TMP + 1), r(TMP + 2));
        self.o.push(S::Set(CA, E::Of(C::B, Box::new(Fl { op: Fo::Adc, w: z, a: a.clone(), b: b.clone(), c: c.clone() }))));
        self.rc(d, bi(B::Add, z, bi(B::Add, z, a, b), c), rc)
    }
    fn mem(&mut self, load: bool, t: u32, a: E, n: u8, sx: bool) { if load { let e = ld(a, n); let z = self.z; self.put(t, if sx && n < z { un(U::Zx, z, un(U::Sx, n, e)) } else { e }) } else { self.o.push(S::St(a, x(t), n)) } }
    fn fmem(&mut self, load: bool, t: u32, a: E, n: u8) { if load { let e = ld(a, n); self.fp(t, if n == 4 { un(U::FF(8), 4, e) } else { e }) } else { let e = if n == 4 { un(U::FF(4), 8, fr(t)) } else { fr(t) }; self.o.push(S::St(a, e, n)) } }
}
/// Is bit `b` of the condition register set?
fn crbit(b: u32) -> E { E::Cc([C::Cl, C::Cg, C::Z, C::P][b as usize & 3], (b >> 2) as u8) }
fn rotmask(mb: u32, me: u32) -> u64 { let a = 0xffff_ffffu32 >> mb; let b = if me == 31 { u32::MAX } else { !(0xffff_ffffu32 >> (me + 1)) }; (if mb <= me { a & b } else { a | b }) as u64 }
fn rot32(a: E, n: u64) -> E { if n == 0 { un(U::Zx, 4, a) } else { bi(B::Ror, 4, a, k(32 - n)) } }

pub fn lift(w: u32, pc: u64, z: u8, be: bool, o: &mut Vec<S>) { let n = o.len(); if one(&mut L { o, z, be }, w, pc).is_none() { o.truncate(n); o.push(S::No(format!("{w:08x}"))) } }
/// A conditional branch: count down, test, go.
fn cond(l: &mut L, bo: u32, b: u32, ctr: bool) -> E {
    let c = if bo & 16 != 0 { k(1) } else if bo & 8 != 0 { crbit(b) } else { ir::not(crbit(b)) };
    if bo & 4 == 0 && ctr { let z = l.z; let e = l.add(r(CTR), -1); l.o.push(S::Set(CTR, e)); let t = bi(if bo & 2 != 0 { B::Eq } else { B::Ne }, z, r(CTR), k(0)); if c == k(1) { t } else { bi(B::And, 4, t, c) } } else { c }
}
fn one(l: &mut L, w: u32, pc: u64) -> Option<()> {
    let z = l.z; let m = mask(z);
    let (op, d, a, b, rc) = (w >> 26, w >> 21 & 31, w >> 16 & 31, w >> 11 & 31, w & 1 != 0);
    let si = (w & 0xffff) as i16 as i64; let ui = (w & 0xffff) as u64;
    let to = |base: u64, off: i64| (if w & 2 != 0 { 0 } else { base }).wrapping_add(off as u64) & m;
    let at = |l: &L| l.add(z0(a), si);
    match op {
        18 => { let t = to(pc, ((w & 0x3ff_fffc) as i64) << 38 >> 38); if rc { l.o.push(S::Set(LR, k(pc + 4))); l.o.push(S::Call(To::At(t))) } else { l.o.push(S::Jmp(To::At(t))) } }
        16 => {
            let t = to(pc, (w & 0xfffc) as i16 as i64);
            if rc { l.o.push(S::Set(LR, k(pc + 4))); if t == pc + 4 { return Some(()) } let c = cond(l, d, a, true); l.o.push(if c == k(1) { S::Call(To::At(t)) } else { S::If(c, vec![S::Call(To::At(t))]) }); return Some(()) }
            let c = cond(l, d, a, true); l.o.push(if c == k(1) { S::Jmp(To::At(t)) } else { S::Br(c, t) })
        }
        19 => match w >> 1 & 0x3ff {
            16 | 528 => {
                let ctr = w >> 1 & 0x3ff == 528; let c = cond(l, d, a, !ctr); let t = if ctr { r(CTR) } else { r(LR) };
                let v = if rc { l.o.push(S::Set(TMP + 3, t)); l.o.push(S::Set(LR, k(pc + 4))); S::Call(To::Reg(r(TMP + 3))) } else if ctr { S::Jmp(To::Reg(t)) } else { S::Ret };
                l.o.push(if c == k(1) { v } else { S::If(c, vec![v]) })
            }
            0 => { let (f, g) = (d >> 2, a >> 2); let e = (0..4).fold(k(0), |e, i| bi(B::Or, 4, e, bi(B::Shl, 4, crbit(g * 4 + i), k(3 - i as u64)))); l.fl(f, Fo::Cr, 4, e, k(0)) }
            x @ (33 | 129 | 193 | 225 | 257 | 289 | 417 | 449) => {
                let (p, q) = (crbit(a), crbit(b)); let n = |e| ir::not(e);
                let v = match x { 33 => n(bi(B::Or, 4, p, q)), 129 => bi(B::And, 4, p, n(q)), 193 => if a == b { k(0) } else { bi(B::Xor, 4, p, q) }, 225 => n(bi(B::And, 4, p, q)), 257 => bi(B::And, 4, p, q), 289 => if a == b { k(1) } else { bi(B::Eq, 4, p, q) }, 417 => bi(B::Or, 4, p, n(q)), _ => bi(B::Or, 4, p, q) };
                let f = d >> 2; let e = (0..4).fold(k(0), |e, i| bi(B::Or, 4, e, bi(B::Shl, 4, if i == d & 3 { v.clone() } else { crbit(f * 4 + i) }, k(3 - i as u64)))); l.fl(f, Fo::Cr, 4, e, k(0))
            }
            150 => {} _ => return None,
        },
        7 => { let e = bi(B::Mul, z, x(a), k(si as u64 & m)); l.put(d, e) }
        8 => l.carry(d, un(U::Not, z, x(a)), k(si as u64 & m), k(1), false), 12 => l.carry(d, x(a), k(si as u64 & m), k(0), false), 13 => l.carry(d, x(a), k(si as u64 & m), k(0), true),
        10 | 11 => { let n = if w >> 21 & 1 != 0 { 8 } else { 4 }; if n > z { return None } l.fl(d >> 2, if op == 11 { Fo::CmpS } else { Fo::CmpU }, n, x(a), k(if op == 11 { si as u64 & mask(n) } else { ui })) }
        14 => { let e = at(l); l.put(d, e) } 15 => { let e = l.add(z0(a), si << 16); l.put(d, e) }
        20 | 21 | 23 => {
            let (sh, mb, me) = (b, w >> 6 & 31, w >> 1 & 31); let mk = rotmask(mb, me);
            let e = if op == 23 { bi(B::And, 4, bi(B::Ror, 4, x(d), un(U::Neg, 4, x(b))), k(mk)) } else if op == 21 {
                // The usual uses are plain shifts and fields.
                if mb == 0 && me == 31 - sh { bi(B::Shl, 4, x(d), k(sh as u64)) } else if me == 31 && sh != 0 && mb >= 32 - sh { bi(B::And, 4, bi(B::Shr, 4, x(d), k(32 - sh as u64)), k(mk)) } else if mb <= me && me <= 31 - sh { bi(B::And, 4, bi(B::Shl, 4, x(d), k(sh as u64)), k(mk)) } else { bi(B::And, 4, rot32(x(d), sh as u64), k(mk)) }
            } else { bi(B::Or, z, bi(B::And, z, x(a), k(!mk & m)), bi(B::And, 4, rot32(x(d), sh as u64), k(mk))) };
            // A mask that wraps takes in the top half too, where the rotated word is repeated.
            if z == 8 && mb > me { if op != 21 { return None } l.o.push(S::Set(TMP, rot32(x(d), sh as u64))); l.rc(a, bi(B::Or, 8, bi(B::And, 8, r(TMP), k(mk)), bi(B::Shl, 8, r(TMP), k(32))), rc); return Some(()) }
            l.rc(a, e, rc)
        }
        24 => { let e = bi(B::Or, z, x(d), k(ui)); if !(w == 0x6000_0000) { l.put(a, e) } } 25 => { let e = bi(B::Or, z, x(d), k(ui << 16)); l.put(a, e) } 26 => { let e = bi(B::Xor, z, x(d), k(ui)); l.put(a, e) } 27 => { let e = bi(B::Xor, z, x(d), k(ui << 16)); l.put(a, e) } 28 => l.rc(a, bi(B::And, z, x(d), k(ui)), true), 29 => l.rc(a, bi(B::And, z, x(d), k(ui << 16)), true),
        30 if z == 8 => {
            let sh = (b | (w >> 1 & 1) << 5) as u64; let mx = (w >> 6 & 31 | w & 0x20) as u64;
            let rot = |e: E, n: u64| if n == 0 { e } else { bi(B::Ror, 8, e, k(64 - n)) };
            let e = match w >> 2 & 7 {
                0 => if sh != 0 && mx >= 64 - sh { bi(B::And, 8, bi(B::Shr, 8, x(d), k(64 - sh)), k(u64::MAX >> mx)) } else { bi(B::And, 8, rot(x(d), sh), k(u64::MAX >> mx)) },
                1 => if mx == 63 - sh { bi(B::Shl, 8, x(d), k(sh)) } else { bi(B::And, 8, rot(x(d), sh), k(u64::MAX << (63 - mx))) },
                2 => { if mx > 63 - sh { bi(B::And, 8, rot(x(d), sh), k(u64::MAX >> mx | u64::MAX << sh)) } else { bi(B::Shl, 8, bi(B::And, 8, x(d), k((u64::MAX >> mx) >> sh)), k(sh)) } }
                3 => { let mk = if mx <= 63 - sh { u64::MAX >> mx & u64::MAX << sh } else { u64::MAX >> mx | u64::MAX << sh }; bi(B::Or, 8, bi(B::And, 8, x(a), k(!mk)), bi(B::And, 8, rot(x(d), sh), k(mk))) }
                4 => { let v = bi(B::Ror, 8, x(d), un(U::Neg, 8, x(b))); bi(B::And, 8, v, k(if w >> 1 & 1 == 0 { u64::MAX >> mx } else { u64::MAX << (63 - mx) })) }
                _ => return None,
            };
            l.rc(a, e, rc)
        }
        31 => return ext(l, w, pc),
        32..=45 => { let (n, load, sx) = [(4u8, true, false), (1, true, false), (4, false, false), (1, false, false), (2, true, false), (2, true, true), (2, false, false)][((op - 32) / 2) as usize]; let upd = op & 1 != 0; let e = at(l); if upd { l.o.push(S::Set(TMP, e)); l.mem(load, d, r(TMP), n, sx); l.put(a, r(TMP)) } else { l.mem(load, d, e, n, sx) } }
        46 | 47 => { let e = at(l); l.o.push(S::Set(TMP, e)); for g in d..32 { let p = l.add(r(TMP), (g - d) as i64 * 4); l.mem(op == 46, g, p, 4, false) } }
        48..=55 => { let e = at(l); l.o.push(S::Set(TMP, e)); l.fmem(op < 52, d, r(TMP), if op & 2 != 0 { 8 } else { 4 }); if op & 1 != 0 { l.put(a, r(TMP)) } }
        58 if z == 8 => { let e = l.add(z0(a), (w & 0xfffc) as i16 as i64); match w & 3 { 0 => l.mem(true, d, e, 8, false), 1 => { l.o.push(S::Set(TMP, e)); l.mem(true, d, r(TMP), 8, false); l.put(a, r(TMP)) } 2 => l.mem(true, d, e, 4, true), _ => return None } }
        62 if z == 8 => { let e = l.add(z0(a), (w & 0xfffc) as i16 as i64); match w & 3 { 0 => l.mem(false, d, e, 8, false), 1 => { l.o.push(S::Set(TMP, e)); l.mem(false, d, r(TMP), 8, false); l.put(a, r(TMP)) } _ => return None } }
        59 | 63 => return float(l, w), 60 => return vsx(l, w), 4 => return altivec(l, w),
        3 | 2 => trap(l, d, x(a), k(si as u64 & m), if op == 3 { 4 } else { 8 }),
        _ => return None,
    }
    Some(())
}
fn trap(l: &mut L, to: u32, a: E, b: E, n: u8) {
    let c = [(16, bi(B::LtS, n, a.clone(), b.clone())), (8, bi(B::LtS, n, b.clone(), a.clone())), (4, bi(B::Eq, n, a.clone(), b.clone())), (2, bi(B::LtU, n, a.clone(), b.clone())), (1, bi(B::LtU, n, b, a))].into_iter().filter(|x| to & x.0 != 0).fold(k(0), |e, x| bi(B::Or, 4, e, x.1));
    let v = S::No("trap".into()); l.o.push(if to == 31 { v } else { S::If(c, vec![v]) })
}
fn ext(l: &mut L, w: u32, pc: u64) -> Option<()> {
    let _ = pc; let z = l.z; let m = mask(z);
    let (d, a, b, rc) = (w >> 21 & 31, w >> 16 & 31, w >> 11 & 31, w & 1 != 0);
    let xo = w >> 1 & 0x3ff;
    let (ea, n) = (bi(B::Add, z, z0(a), x(b)), |v: E| un(U::Not, z, v));
    if xo & 0x1f == 15 { l.put(d, sel(crbit(w >> 6 & 31), z0(a), x(b))); return Some(()) }
    let ze = |e: E| un(U::Zx, 4, e); let sx = |e: E, n: u8| un(U::Zx, z, un(U::Sx, n, e));
    // Arithmetic; bit 512 only asks to record overflow, which nothing here reads.
    match xo & 0x1ff {
        266 => { l.rc(d, bi(B::Add, z, x(a), x(b)), rc); return Some(()) } 40 => { l.rc(d, bi(B::Sub, z, x(b), x(a)), rc); return Some(()) } 10 => { l.carry(d, x(a), x(b), k(0), rc); return Some(()) } 8 => { l.carry(d, n(x(a)), x(b), k(1), rc); return Some(()) }
        138 => { l.carry(d, x(a), x(b), r(CA), rc); return Some(()) } 136 => { l.carry(d, n(x(a)), x(b), r(CA), rc); return Some(()) } 202 => { l.carry(d, x(a), k(0), r(CA), rc); return Some(()) } 200 => { l.carry(d, n(x(a)), k(0), r(CA), rc); return Some(()) } 234 => { l.carry(d, x(a), k(m), r(CA), rc); return Some(()) } 232 => { l.carry(d, n(x(a)), k(m), r(CA), rc); return Some(()) }
        104 => { l.rc(d, un(U::Neg, z, x(a)), rc); return Some(()) }
        235 => { let e = if z == 8 { bi(B::Mul, 8, un(U::Sx, 4, x(a)), un(U::Sx, 4, x(b))) } else { bi(B::Mul, 4, x(a), x(b)) }; l.rc(d, e, rc); return Some(()) } 233 if z == 8 => { l.rc(d, bi(B::Mul, 8, x(a), x(b)), rc); return Some(()) }
        491 | 459 | 489 | 457 => { let w8 = xo & 0x1ff == 489 || xo & 0x1ff == 457; let nn = if w8 { 8 } else { 4 }; if nn > z { return None } let o = if matches!(xo & 0x1ff, 491 | 489) { B::DivS } else { B::DivU }; l.rc(d, bi(o, nn, x(a), x(b)), rc); return Some(()) }
        75 => { l.rc(d, bi(B::MulHS, 4, x(a), x(b)), rc); return Some(()) } 11 => { l.rc(d, bi(B::MulHU, 4, x(a), x(b)), rc); return Some(()) } 73 if z == 8 => { l.rc(d, bi(B::MulHS, 8, x(a), x(b)), rc); return Some(()) } 9 if z == 8 => { l.rc(d, bi(B::MulHU, 8, x(a), x(b)), rc); return Some(()) }
        _ => {}
    }
    let sh6 = |e: E, w8: bool| bi(B::And, 4, e, k(if w8 { 127 } else { 63 }));
    let mem: Option<(u8, bool, bool, bool)> = match xo { 23 => Some((4, true, false, false)), 55 => Some((4, true, false, true)), 87 => Some((1, true, false, false)), 119 => Some((1, true, false, true)), 279 => Some((2, true, false, false)), 311 => Some((2, true, false, true)), 343 => Some((2, true, true, false)), 375 => Some((2, true, true, true)), 151 => Some((4, false, false, false)), 183 => Some((4, false, false, true)), 215 => Some((1, false, false, false)), 247 => Some((1, false, false, true)), 407 => Some((2, false, false, false)), 439 => Some((2, false, false, true)),
        21 if z == 8 => Some((8, true, false, false)), 53 if z == 8 => Some((8, true, false, true)), 149 if z == 8 => Some((8, false, false, false)), 181 if z == 8 => Some((8, false, false, true)), 341 if z == 8 => Some((4, true, true, false)), 373 if z == 8 => Some((4, true, true, true)), 20 => Some((4, true, false, false)), 84 if z == 8 => Some((8, true, false, false)), 52 => Some((1, true, false, false)), 116 => Some((2, true, false, false)), _ => None };
    if let Some((n, load, sx, upd)) = mem { l.o.push(S::Set(TMP, ea)); l.mem(load, d, r(TMP), n, sx); if upd { l.put(a, r(TMP)) } return Some(()) }
    match xo {
        28 => l.rc(a, bi(B::And, z, x(d), x(b)), rc), 60 => l.rc(a, bi(B::And, z, x(d), n(x(b))), rc), 444 => l.rc(a, bi(B::Or, z, x(d), x(b)), rc), 412 => l.rc(a, bi(B::Or, z, x(d), n(x(b))), rc), 316 => l.rc(a, bi(B::Xor, z, x(d), x(b)), rc), 124 => l.rc(a, n(bi(B::Or, z, x(d), x(b))), rc), 476 => l.rc(a, n(bi(B::And, z, x(d), x(b))), rc), 284 => l.rc(a, n(bi(B::Xor, z, x(d), x(b))), rc),
        24 => l.rc(a, bi(B::Shl, 4, x(d), sh6(x(b), false)), rc), 536 => l.rc(a, bi(B::Shr, 4, x(d), sh6(x(b), false)), rc), 27 if z == 8 => l.rc(a, bi(B::Shl, 8, x(d), sh6(x(b), true)), rc), 539 if z == 8 => l.rc(a, bi(B::Shr, 8, x(d), sh6(x(b), true)), rc),
        824 | 792 | 826 | 827 | 794 => { // arithmetic shifts leave a carry when a negative number loses ones
            let w8 = matches!(xo, 826 | 827 | 794); if w8 && z == 4 { return None } let nn = if w8 { 8u8 } else { 4 };
            let s = match xo { 824 => k(b as u64), 826 => k(b as u64), 827 => k(b as u64 | 32), _ => sh6(x(b), w8) };
            l.o.push(S::Set(TMP, x(d))); l.o.push(S::Set(TMP + 1, s)); let (v, s) = (r(TMP), r(TMP + 1));
            let e = bi(B::Sar, nn, v.clone(), s.clone()); let e = if nn < z { un(U::Zx, z, un(U::Sx, 4, e)) } else { e };
            l.o.push(S::Set(CA, bi(B::And, 4, bi(B::LtS, nn, v.clone(), k(0)), bi(B::Ne, nn, bi(B::Shl, nn, bi(B::Sar, nn, v.clone(), s.clone()), s), v)))); l.rc(a, e, rc)
        }
        26 => l.rc(a, un(U::Clz, 4, x(d)), rc), 58 if z == 8 => l.rc(a, un(U::Clz, 8, x(d)), rc), 538 => l.rc(a, un(U::Ctz, 4, x(d)), rc), 570 if z == 8 => l.rc(a, un(U::Ctz, 8, x(d)), rc), 954 => l.rc(a, sx(x(d), 1), rc), 922 => l.rc(a, sx(x(d), 2), rc), 986 if z == 8 => l.rc(a, sx(x(d), 4), rc),
        378 => l.put(a, if z == 8 { bi(B::Or, 8, un(U::Pop, 4, x(d)), bi(B::Shl, 8, un(U::Pop, 4, bi(B::Shr, 8, x(d), k(32))), k(32))) } else { un(U::Pop, 4, x(d)) }), 506 if z == 8 => l.put(a, un(U::Pop, 8, x(d))),
        0 | 32 => { let n = if w >> 21 & 1 != 0 { 8 } else { 4 }; if n > z { return None } l.fl(d >> 2, if xo == 0 { Fo::CmpS } else { Fo::CmpU }, n, x(a), x(b)) }
        534 => l.put(d, un(U::Bswap, 4, ld(ea, 4))), 790 => l.put(d, un(U::Bswap, 2, ld(ea, 2))), 532 if z == 8 => l.put(d, un(U::Bswap, 8, ld(ea, 8))), 662 => l.o.push(S::St(ea, un(U::Bswap, 4, x(d)), 4)), 918 => l.o.push(S::St(ea, un(U::Bswap, 2, x(d)), 2)), 660 if z == 8 => l.o.push(S::St(ea, un(U::Bswap, 8, x(d)), 8)),
        150 | 214 | 694 | 726 => { l.o.push(S::St(ea, x(d), match xo { 150 => 4, 214 => 8, 694 => 1, _ => 2 })); l.fl(0, Fo::CmpS, 4, k(0), k(0)) }
        535 => l.fmem(true, d, ea, 4), 599 => l.fmem(true, d, ea, 8), 663 => l.fmem(false, d, ea, 4), 727 => l.fmem(false, d, ea, 8), 567 | 631 | 695 | 759 => { l.o.push(S::Set(TMP, ea)); l.fmem(xo < 640, d, r(TMP), if xo & 64 != 0 { 8 } else { 4 }); l.put(a, r(TMP)) }
        983 => l.o.push(S::St(ea, fr(d), 4)), 855 => { l.fp(d, un(U::Sx, 4, ld(ea, 4))) } 887 => l.fp(d, ld(ea, 4)),
        339 => { let s = a | b << 5; let e = match s { 8 => r(LR), 9 => r(CTR), 1 => bi(B::Shl, 4, r(CA), k(29)), 256 => r(VRS), 268 | 269 => return None, _ => return None }; l.put(d, e) }
        467 => { let s = a | b << 5; match s { 8 => l.o.push(S::Set(LR, x(d))), 9 => l.o.push(S::Set(CTR, x(d))), 1 => l.o.push(S::Set(CA, bi(B::And, 4, bi(B::Shr, 4, x(d), k(29)), k(1)))), 256 => l.o.push(S::Set(VRS, x(d))), _ => return None } }
        19 => { let e = if w >> 20 & 1 != 0 { let mk = w >> 12 & 255; let f = mk.leading_zeros() - 24; (0..4).fold(k(0), |e, i| bi(B::Or, 4, e, bi(B::Shl, 4, crbit(f * 4 + i), k((31 - f * 4 - i) as u64)))) } else { (0..32).fold(k(0), |e, i| bi(B::Or, 4, e, bi(B::Shl, 4, crbit(i), k(31 - i as u64)))) }; l.put(d, e) }
        144 => { let mk = w >> 12 & 255; for f in 0..8 { if mk >> (7 - f) & 1 != 0 { l.fl(f, Fo::Cr, 4, bi(B::And, 4, bi(B::Shr, 4, x(d), k((28 - f * 4) as u64)), k(15)), k(0)) } } }
        4 => trap(l, d, x(a), x(b), 4), 68 if z == 8 => trap(l, d, x(a), x(b), 8),
        779 if z == 8 => l.put(d, bi(B::RemS, 4, x(a), x(b))), 267 => l.put(d, bi(B::RemU, 4, x(a), x(b))), 777 if z == 8 => l.put(d, bi(B::RemS, 8, x(a), x(b))), 265 if z == 8 => l.put(d, bi(B::RemU, 8, x(a), x(b))),
        // Moves between the two register files.
        51 if z == 8 => l.put(a, r(vs(d + 32 * (w & 1), 0))), 115 if z == 8 => l.put(a, ze(r(vs(d + 32 * (w & 1), 0)))), 179 if z == 8 => l.o.push(S::Set(vs(d + 32 * (w & 1), 0), x(a))), 211 if z == 8 => l.o.push(S::Set(vs(d + 32 * (w & 1), 0), un(U::Sx, 4, x(a)))), 243 if z == 8 => l.o.push(S::Set(vs(d + 32 * (w & 1), 0), ze(x(a)))), 307 if z == 8 => l.put(a, r(vs(d + 32 * (w & 1), 1))),
        435 if z == 8 => { let t = d + 32 * (w & 1); l.o.push(S::Set(vs(t, 1), x(b))); l.o.push(S::Set(vs(t, 0), z0(a))) } 403 if z == 8 => { let t = d + 32 * (w & 1); let e = bi(B::Or, 8, ze(x(a)), bi(B::Shl, 8, x(a), k(32))); l.o.push(S::Set(vs(t, 0), e)); l.o.push(S::Set(vs(t, 1), r(vs(t, 0)))) }
        // Vector and vector-scalar memory. `ea` is worked out once.
        588 | 844 | 524 | 76 | 12 | 332 | 780 | 716 | 972 | 652 | 140 | 908 | 103 | 231 | 268 | 396 | 359 | 487 => {
            let t = if matches!(xo, 103 | 231 | 359 | 487) { d + 32 } else { d + 32 * (w & 1) }; let (h, g) = (vs(t, 0), vs(t, 1));
            l.o.push(S::Set(TMP, if matches!(xo, 103 | 231 | 359 | 487) { bi(B::And, z, ea, k(!15 & m)) } else { ea })); let p = r(TMP); let q = l.add(r(TMP), 8);
            match xo {
                588 => { l.o.push(S::Set(h, ld(p, 8))); l.o.push(S::Set(g, k(0))) } 524 => l.o.push(S::Set(h, un(U::FF(8), 4, ld(p, 4)))), 76 => l.o.push(S::Set(h, un(U::Sx, 4, ld(p, 4)))), 12 => l.o.push(S::Set(h, ld(p, 4))),
                844 => { l.o.push(S::Set(h, ld(p, 8))); l.o.push(S::Set(g, ld(q, 8))) } 332 => { l.o.push(S::Set(h, ld(p, 8))); l.o.push(S::Set(g, r(h))) }
                716 => l.o.push(S::St(p, r(h), 8)), 652 => l.o.push(S::St(p, un(U::FF(4), 8, r(h)), 4)), 140 => l.o.push(S::St(p, r(h), 4)), 972 => { l.o.push(S::St(p, r(h), 8)); l.o.push(S::St(q, r(g), 8)) }
                780 | 908 => { let w4 = |i: i64| (if i < 2 { h } else { g }, 32 - 32 * (i as u64 & 1)); if xo == 780 { for i in [0i64, 2] { let a = l.add(r(TMP), i * 4); let b = l.add(r(TMP), i * 4 + 4); l.o.push(S::Set(w4(i).0, bi(B::Or, 8, bi(B::Shl, 8, ld(a, 4), k(32)), ld(b, 4)))) } } else { for i in 0..4 { let (g, s) = w4(i); let a = l.add(r(TMP), i * 4); l.o.push(S::St(a, bi(B::Shr, 8, r(g), k(s)), 4)) } } }
                // A whole register at once, in the machine's own byte order; which half comes first depends on it.
                103 | 359 | 268 => { let (p, q) = if l.be { (p, q) } else { (q, p) }; l.o.push(S::Set(h, ld(p, 8))); l.o.push(S::Set(g, ld(q, 8))) } _ => { let (p, q) = if l.be { (p, q) } else { (q, p) }; l.o.push(S::St(p, r(h), 8)); l.o.push(S::St(q, r(g), 8)) }
            }
        }
        598 | 86 | 278 | 246 | 54 | 470 | 854 => {} // caches and barriers
        _ => return None,
    }
    Some(())
}
fn float(l: &mut L, w: u32) -> Option<()> {
    let (d, a, b, c) = (w >> 21 & 31, w >> 16 & 31, w >> 11 & 31, w >> 6 & 31);
    let one = w >> 26 == 59; let xo = w >> 1 & 0x3ff;
    if w & 1 != 0 { return None }
    // Single-precision results are rounded and then held as doubles.
    let nar = |e: E| if one { un(U::FF(8), 4, un(U::FF(4), 8, e)) } else { e };
    let neg = |e: E| un(U::FNeg, 8, e); let sg = |e: E| un(U::FF(4), 8, e);
    // Doing a single operation on single inputs rounds once, as the machine does.
    let two = |o: B, p: E, q: E| if one { un(U::FF(8), 4, bi(o, 4, sg(p), sg(q))) } else { bi(o, 8, p, q) };
    let three = |p: E, q: E, s: E| if one { un(U::FF(8), 4, E::Fma(4, Box::new([sg(p), sg(q), sg(s)]))) } else { E::Fma(8, Box::new([p, q, s])) };
    match xo & 31 { 18 => { l.fp(d, two(B::FDiv, fr(a), fr(b))); return Some(()) } 20 => { l.fp(d, two(B::FSub, fr(a), fr(b))); return Some(()) } 21 => { l.fp(d, two(B::FAdd, fr(a), fr(b))); return Some(()) } 25 => { l.fp(d, two(B::FMul, fr(a), fr(c))); return Some(()) } 22 => { l.fp(d, nar(un(U::FSqrt, 8, fr(b)))); return Some(()) }
        29 => { l.fp(d, three(fr(a), fr(c), fr(b))); return Some(()) } 28 => { l.fp(d, three(fr(a), fr(c), neg(fr(b)))); return Some(()) } 31 => { l.fp(d, neg(three(fr(a), fr(c), fr(b)))); return Some(()) } 30 => { l.fp(d, neg(three(fr(a), fr(c), neg(fr(b))))); return Some(()) }
        23 if !one => { l.fp(d, sel(bi(B::FLe, 8, k(0), fr(a)), fr(c), fr(b))); return Some(()) } _ => {} }
    let whole = |e: E, u: U, n: u8, sg: bool| { let nan = k(if sg { 1 << (n as u32 * 8 - 1) } else { 0 }); let v = sel(bi(B::FUno, 8, e.clone(), e.clone()), nan, un(u, 8, e)); if n == 4 { v } else { v } };
    let e = match (one, xo) {
        (true, 846) => nar1(un(U::SF(4), 8, fr(b))), (true, 974) => nar1(un(U::UF(4), 8, fr(b))),
        (true, _) => return None,
        (_, 0 | 32) => { l.fl(d >> 2, Fo::FCmpP, 8, fr(a), fr(b)); return Some(()) }
        (_, 72) => fr(b), (_, 40) => neg(fr(b)), (_, 264) => un(U::FAbs, 8, fr(b)), (_, 136) => neg(un(U::FAbs, 8, fr(b))), (_, 8) => bi(B::FSgn(0), 8, fr(b), fr(a)), (_, 12) => un(U::FF(8), 4, un(U::FF(4), 8, fr(b))),
        (_, 15) => whole(fr(b), U::FS(4), 4, true), (_, 14) => whole(un(U::FNear, 8, fr(b)), U::FS(4), 4, true), (_, 143) => whole(fr(b), U::FU(4), 4, false), (_, 815) => whole(fr(b), U::FS(8), 8, true), (_, 814) => whole(un(U::FNear, 8, fr(b)), U::FS(8), 8, true), (_, 943) => whole(fr(b), U::FU(8), 8, false), (_, 846) => un(U::SF(8), 8, fr(b)), (_, 974) => un(U::UF(8), 8, fr(b)),
        (_, 392) => un(U::FAway, 8, fr(b)), (_, 424) => un(U::FTrunc, 8, fr(b)), (_, 456) => un(U::FCeil, 8, fr(b)), (_, 488) => un(U::FFloor, 8, fr(b)),
        (_, 583) => k(0), (_, 711 | 38 | 70 | 134) => return Some(()), _ => return None,
    };
    l.fp(d, e);
    Some(())
}
fn nar1(e: E) -> E { un(U::FF(8), 4, e) }
fn vsx(l: &mut L, w: u32) -> Option<()> {
    let (t, a, b) = (w >> 21 & 31 | (w & 1) << 5, w >> 16 & 31 | (w >> 2 & 1) << 5, w >> 11 & 31 | (w >> 1 & 1) << 5);
    let h = |n: u32| r(vs(n, 0));
    let set = |l: &mut L, e: E| l.o.push(S::Set(vs(t, 0), e));
    let both = |l: &mut L, f: &dyn Fn(E, E) -> E| { for i in 0..2 { l.o.push(S::Set(TMP + 4 + i, f(r(vs(a, i)), r(vs(b, i))))) } for i in 0..2 { l.o.push(S::Set(vs(t, i), r(TMP + 4 + i))) } };
    let sg = |e: E| un(U::FF(4), 8, e); let nar = |e: E| un(U::FF(8), 4, e);
    let whole = |e: E, u: U, n: u8, sign: bool| sel(bi(B::FUno, 8, e.clone(), e.clone()), k(if sign { 1 << (n as u32 * 8 - 1) } else { 0 }), un(u, 8, e));
    let neg = |e: E| un(U::FNeg, 8, e);
    if w >> 4 & 3 == 3 { let c = w >> 6 & 31 | (w >> 3 & 1) << 5; for i in 0..2 { let m = r(vs(c, i)); l.o.push(S::Set(TMP + 4 + i, bi(B::Or, 8, bi(B::And, 8, r(vs(b, i)), m.clone()), bi(B::And, 8, r(vs(a, i)), un(U::Not, 8, m))))) } for i in 0..2 { l.o.push(S::Set(vs(t, i), r(TMP + 4 + i))) } return Some(()) }
    if w >> 3 & 31 == 10 && w >> 10 & 1 == 0 { let dm = w >> 8 & 3; l.o.push(S::Set(TMP + 4, r(vs(a, (dm >> 1) as Reg)))); l.o.push(S::Set(TMP + 5, r(vs(b, (dm & 1) as Reg)))); l.o.push(S::Set(vs(t, 0), r(TMP + 4))); l.o.push(S::Set(vs(t, 1), r(TMP + 5))); return Some(()) }
    let xo3 = w >> 3 & 255;
    match xo3 {
        32 => set(l, bi(B::FAdd, 8, h(a), h(b))), 40 => set(l, bi(B::FSub, 8, h(a), h(b))), 48 => set(l, bi(B::FMul, 8, h(a), h(b))), 56 => set(l, bi(B::FDiv, 8, h(a), h(b))),
        0 => set(l, nar(bi(B::FAdd, 4, sg(h(a)), sg(h(b))))), 8 => set(l, nar(bi(B::FSub, 4, sg(h(a)), sg(h(b))))), 16 => set(l, nar(bi(B::FMul, 4, sg(h(a)), sg(h(b))))), 24 => set(l, nar(bi(B::FDiv, 4, sg(h(a)), sg(h(b))))),
        33 | 41 | 49 | 57 | 161 | 169 | 177 | 185 => { let m = xo3 & 8 != 0; let s = xo3 & 16 != 0; let (y, c) = if m { (h(t), h(b)) } else { (h(b), h(t)) }; let e = E::Fma(8, Box::new([h(a), y, if s { neg(c) } else { c }])); set(l, if xo3 >= 128 { neg(e) } else { e }) }
        1 | 9 | 17 | 25 | 129 | 137 | 145 | 153 => { let m = xo3 & 8 != 0; let s = xo3 & 16 != 0; let (y, c) = if m { (h(t), h(b)) } else { (h(b), h(t)) }; let e = nar(E::Fma(4, Box::new([sg(h(a)), sg(y), sg(if s { neg(c) } else { c })]))); set(l, if xo3 >= 128 { neg(e) } else { e }) }
        35 | 43 => l.fl(w >> 23 & 7, Fo::FCmpP, 8, h(a), h(b)), 160 => set(l, bi(B::FMaxN, 8, h(a), h(b))), 168 => set(l, bi(B::FMinN, 8, h(a), h(b))), 176 => set(l, bi(B::FSgn(0), 8, h(b), h(a))),
        130 => both(l, &|x, y| bi(B::And, 8, x, y)), 138 => both(l, &|x, y| bi(B::And, 8, x, un(U::Not, 8, y))), 146 => if a == b { for i in 0..2 { l.o.push(S::Set(vs(t, i), r(vs(a, i)))) } if a == b { return Some(()) } } else { both(l, &|x, y| bi(B::Or, 8, x, y)) }, 154 => if a == b { for i in 0..2 { l.o.push(S::Set(vs(t, i), k(0))) } } else { both(l, &|x, y| bi(B::Xor, 8, x, y)) }, 162 => both(l, &|x, y| un(U::Not, 8, bi(B::Or, 8, x, y))), 170 => both(l, &|x, y| bi(B::Or, 8, x, un(U::Not, 8, y))), 178 => both(l, &|x, y| un(U::Not, 8, bi(B::And, 8, x, y))), 186 => both(l, &|x, y| un(U::Not, 8, bi(B::Xor, 8, x, y))),
        18 | 50 => { let hi = (xo3 == 50) as Reg; l.o.push(S::Set(TMP + 4, r(vs(a, hi)))); l.o.push(S::Set(TMP + 5, r(vs(b, hi)))); let (x, y) = (r(TMP + 4), r(TMP + 5)); l.o.push(S::Set(vs(t, 0), bi(B::Or, 8, bi(B::And, 8, x.clone(), k(0xffff_ffff_0000_0000)), bi(B::Shr, 8, y.clone(), k(32))))); l.o.push(S::Set(vs(t, 1), bi(B::Or, 8, bi(B::Shl, 8, x, k(32)), un(U::Zx, 4, y)))) }
        _ => {
            let xo2 = w >> 2 & 511; let rnd = |u: U| un(u, 8, h(b));
            match xo2 {
                376 => set(l, un(U::SF(8), 8, h(b))), 360 => set(l, un(U::UF(8), 8, h(b))), 312 => set(l, nar(un(U::SF(4), 8, h(b)))), 296 => set(l, nar(un(U::UF(4), 8, h(b)))), 265 => l.o.push(S::Set(vs(t, 0), nar(sg(h(b))))), 281 => set(l, nar(sg(h(b)))), 329 => set(l, nar(un(U::Zx, 4, bi(B::Shr, 8, h(b), k(32))))), 331 => set(l, nar(un(U::Zx, 4, bi(B::Shr, 8, h(b), k(32))))), 267 => set(l, bi(B::Shl, 8, sg(h(b)), k(32))),
                344 => set(l, whole(h(b), U::FS(8), 8, true)), 328 => set(l, whole(h(b), U::FU(8), 8, false)), 88 => set(l, whole(h(b), U::FS(4), 4, true)), 72 => set(l, whole(h(b), U::FU(4), 4, false)),
                345 => set(l, un(U::FAbs, 8, h(b))), 377 => set(l, neg(h(b))), 361 => set(l, neg(un(U::FAbs, 8, h(b)))), 75 => set(l, un(U::FSqrt, 8, h(b))), 11 => set(l, nar(un(U::FSqrt, 4, sg(h(b))))), 73 => set(l, rnd(U::FAway)), 89 => set(l, rnd(U::FTrunc)), 105 => set(l, rnd(U::FCeil)), 121 => set(l, rnd(U::FFloor)), 107 => set(l, rnd(U::FNear)),
                // Two whole numbers to two doubles.
                248 | 232 | 504 | 488 => { let long = xo2 >= 400; for i in 0..2 { let v = r(vs(b, i)); l.o.push(S::Set(TMP + 4 + i, un(if xo2 & 16 != 0 { U::SF(8) } else { U::UF(8) }, if long { 8 } else { 4 }, if long { v } else { bi(B::Shr, 8, v, k(32)) }))) } for i in 0..2 { l.o.push(S::Set(vs(t, i), r(TMP + 4 + i))) } }
                164 => { let i = w >> 16 & 3; let e = un(U::Zx, 4, bi(B::Shr, 8, r(vs(b, (i / 2) as Reg)), k(32 - 32 * (i & 1) as u64))); l.o.push(S::Set(TMP + 4, e)); for i in 0..2 { l.o.push(S::Set(vs(t, i), bi(B::Or, 8, r(TMP + 4), bi(B::Shl, 8, r(TMP + 4), k(32))))) } }
                _ => return None,
            }
        }
    }
    Some(())
}
/// Element-by-element vector instructions. Those that move elements about depend on their order and are
/// spelled out on halves.
fn altivec(l: &mut L, w: u32) -> Option<()> {
    use Vf::*;
    let (d, a, b, c) = (w >> 21 & 31, w >> 16 & 31, w >> 11 & 31, w >> 6 & 31);
    let xo = w & 0x7ff;
    let mut v = |op: Vf, n: u8, imm: u64| { l.o.push(S::Vec(Box::new(Vo { op, w: n, n: 16, d: 32 + d as Reg, a: 32 + a as Reg, b: 32 + b as Reg, imm }))); Some(()) };
    let sz = |x: u32| 1u8 << (x >> 6 & 3);
    match xo {
        0 | 64 | 128 | 192 => v(Add, sz(xo), 0), 1024 | 1088 | 1152 | 1216 => v(Sub, sz(xo), 0), 137 => v(Mul, 4, 0),
        1028 => v(And, 1, 0), 1092 => v(Bic, 1, 0), 1156 => v(Or, 1, 0), 1220 => if a == b { for i in 0..2 { l.o.push(S::Set(vs(32 + d, i), k(0))) } Some(()) } else { v(Eor, 1, 0) }, 1348 => v(Orn, 1, 0),
        2 | 66 | 130 | 194 => v(Max(false), sz(xo), 0), 258 | 322 | 386 | 450 => v(Max(true), sz(xo), 0), 514 | 578 | 642 | 706 => v(Min(false), sz(xo), 0), 770 | 834 | 898 | 962 => v(Min(true), sz(xo), 0),
        6 | 70 | 134 => v(Eq, sz(xo), 0), 199 => v(Eq, 8, 0), 518 | 582 | 646 => v(Gt(false), sz(xo), 0), 711 => v(Gt(false), 8, 0), 774 | 838 | 902 => v(Gt(true), sz(xo), 0), 967 => v(Gt(true), 8, 0),
        780 | 844 | 908 => { let e = 1u8 << (xo >> 6 & 3); let i = ((a << 27) as i32 >> 27) as i64 as u64 & mask(e); let mut p = 0; let mut s = 0; while s < 64 { p |= i << s; s += e as u32 * 8 } for h in 0..2 { l.o.push(S::Set(vs(32 + d, h), k(p))) } Some(()) }
        // Shifts: the count is the low bits of each element of B.
        260 | 324 | 388 | 1476 | 516 | 580 | 644 | 1732 | 772 | 836 | 900 | 964 | 4 | 68 | 132 | 196 => {
            let n = if matches!(xo, 1476 | 1732 | 964 | 196) { 8u8 } else { sz(xo) }; let o = match xo { 260 | 324 | 388 | 1476 => B::Shl, 516 | 580 | 644 | 1732 => B::Shr, 772 | 836 | 900 | 964 => B::Sar, _ => B::Ror };
            for h in 0..2 { let (x, y) = (r(vs(32 + a, h)), r(vs(32 + b, h))); let mut e = k(0); for i in 0..8 / n as u64 { let s = i * n as u64 * 8; let cnt = bi(B::And, 8, bi(B::Shr, 8, y.clone(), k(s)), k(n as u64 * 8 - 1)); let one = if o == B::Ror { bi(o, n, bi(B::Shr, 8, x.clone(), k(s)), un(U::Neg, 1, cnt)) } else { bi(o, n, bi(B::Shr, 8, x.clone(), k(s)), cnt) }; e = bi(B::Or, 8, e, bi(B::Shl, 8, one, k(s))) } l.o.push(S::Set(TMP + 4 + h, e)) }
            for h in 0..2 { l.o.push(S::Set(vs(32 + d, h), r(TMP + 4 + h))) } Some(())
        }
        524 | 588 | 652 => { let e = 1u8 << (xo >> 6 & 3); let i = a & (16 / e as u32 - 1); let s = 64 - (i as u64 * e as u64 % 8 + e as u64) * 8; let x = un(U::Zx, e, bi(B::Shr, 8, r(vs(32 + b, (i * e as u32 / 8) as Reg)), k(s))); l.o.push(S::Set(TMP + 4, bi(B::Mul, 8, x, k(u64::MAX / mask(e))))); for h in 0..2 { l.o.push(S::Set(vs(32 + d, h), r(TMP + 4))) } Some(()) }
        _ if xo & 63 == 44 => { // shift the pair left by bytes
            let n = (c & 15) as u64; let g = [vs(32 + a, 0), vs(32 + a, 1), vs(32 + b, 0), vs(32 + b, 1)]; let (q, s) = ((n / 8) as usize, n % 8 * 8);
            for h in 0..2usize { let e = if s == 0 { r(g[q + h]) } else { bi(B::Or, 8, bi(B::Shl, 8, r(g[q + h]), k(s)), bi(B::Shr, 8, r(g[q + h + 1]), k(64 - s))) }; l.o.push(S::Set(TMP + 4 + h as Reg, e)) }
            for h in 0..2 { l.o.push(S::Set(vs(32 + d, h), r(TMP + 4 + h))) } Some(())
        }
        _ if xo & 63 == 43 => { // pick any sixteen bytes of the pair
            // Table look-up counts bytes from the low end of each half; these count from the high end.
            for h in 0..2u32 { let mut e = k(0); for i in 0..8u64 { let ix = bi(B::And, 8, bi(B::Shr, 8, r(vs(32 + c, h)), k(i * 8)), k(31)); let half = |g: Reg| r(g); let word = sel(bi(B::LtU, 8, ix.clone(), k(8)), half(vs(32 + a, 0)), sel(bi(B::LtU, 8, ix.clone(), k(16)), half(vs(32 + a, 1)), sel(bi(B::LtU, 8, ix.clone(), k(24)), half(vs(32 + b, 0)), half(vs(32 + b, 1))))); let by = un(U::Zx, 1, bi(B::Shr, 8, word, bi(B::Shl, 8, bi(B::Xor, 8, bi(B::And, 8, ix, k(7)), k(7)), k(3)))); e = bi(B::Or, 8, e, bi(B::Shl, 8, by, k(i * 8))) } l.o.push(S::Set(TMP + 4 + h, e)) }
            for h in 0..2 { l.o.push(S::Set(vs(32 + d, h), r(TMP + 4 + h))) } Some(())
        }
        // Interleave the high or low halves.
        12 | 76 | 140 | 268 | 332 | 396 => { let n = 1u32 << (xo >> 6 & 3); let src = if xo >= 268 { 1 } else { 0 }; let bitsn = n as u64 * 8; let per = 4 / n as u64; let (x, y) = (r(vs(32 + a, src)), r(vs(32 + b, src))); for h in 0..2u64 { let mut e = k(0); for i in 0..per { let el = h * per + i; let from = 64 - (el + 1) * bitsn; let to = 64 - (i * 2 + 1) * bitsn; let pick = |v: &E| bi(B::And, 8, bi(B::Shr, 8, v.clone(), k(from)), k(mask(n as u8))); e = bi(B::Or, 8, e, bi(B::Or, 8, bi(B::Shl, 8, pick(&x), k(to)), bi(B::Shl, 8, pick(&y), k(to - bitsn)))) } l.o.push(S::Set(TMP + 4 + h as Reg, e)) } for h in 0..2 { l.o.push(S::Set(vs(32 + d, h), r(TMP + 4 + h))) } Some(()) }
        _ => None,
    }
}
