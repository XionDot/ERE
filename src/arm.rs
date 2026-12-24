//! 32-bit ARM instructions, in both encodings, in the common language. Every address carries the
//! "Thumb" mark in its lowest bit, as the processor itself does it.
use crate::ir::{self, *};

const D8: u64 = 0xffff_ffff;
/// The 64-bit register `n`: two of them make one 128-bit vector register.
fn dr(n: u32) -> Reg { FP + (n / 2) as Reg + if n & 1 != 0 { HI } else { 0 } }
struct L<'a> { o: &'a mut Vec<S>, pc: u64, thumb: bool, /** Inside an IT block, short instructions leave the flags alone. */ it: bool }
fn bit(e: E, n: u64) -> E { bi(B::And, 4, bi(B::Shr, 8, e, k(n)), k(1)) }
/// "Borrow" is the opposite of ARM's carry.
fn borrow(c: E) -> E { ir::not(c) }
impl L<'_> {
    fn x(&self, n: u32) -> E { if n == 15 { k((self.pc + if self.thumb { 4 } else { 8 }) & D8) } else { r(n as Reg) } }
    fn add(&self, a: E, c: i64) -> E { bi(B::Add, 4, a, k(c as u64 & D8)) }
    /// Write a register; the program counter means a jump.
    fn put(&mut self, d: u32, e: E) { if d == 15 { let e = if self.thumb { bi(B::Or, 4, e, k(1)) } else { e }; self.o.push(if e == r(14) { S::Ret } else { S::Jmp(To::Reg(e)) }) } else { self.o.push(S::Set(d as Reg, e)) } }
    /// The same for loads and `bx`, where the value's own lowest bit picks the encoding.
    fn bx(&mut self, d: u32, e: E, back: bool) { if d != 15 { self.o.push(S::Set(d as Reg, e)) } else if back { self.o.push(S::Set(14, e)); self.o.push(S::Ret) } else { self.o.push(S::Jmp(To::Reg(e))) } }
    fn fl(&mut self, op: Fo, a: E, b: E, c: E) { self.o.push(S::Fl(0, Box::new(Fl { op, w: 4, a, b, c }))) }
    fn logic_flags(&mut self, e: E, c: Option<E>) { self.fl(Fo::LogicC, e, E::Cc(C::O, 0), c.map_or(E::Cc(C::B, 0), borrow)) }
    fn dp(&mut self, op: u32, s: bool, d: u32, a: E, b: E, co: Option<E>) {
        let carry = E::Cc(C::Ae, 0);
        let (e, f) = match op {
            0 | 8 => (bi(B::And, 4, a, b), None), 1 | 9 => (bi(B::Xor, 4, a, b), None), 12 => (bi(B::Or, 4, a, b), None), 13 => (un(U::Zx, 4, b), None), 14 => (bi(B::And, 4, a, un(U::Not, 4, b)), None), 15 => (un(U::Not, 4, b), None), 16 => (bi(B::Or, 4, a, un(U::Not, 4, b)), None),
            2 | 10 => (bi(B::Sub, 4, a.clone(), b.clone()), Some((Fo::Sub, a, b, k(0)))), 3 => (bi(B::Sub, 4, b.clone(), a.clone()), Some((Fo::Sub, b, a, k(0)))), 4 | 11 => (bi(B::Add, 4, a.clone(), b.clone()), Some((Fo::AddA, a, b, k(0)))),
            5 => (bi(B::Add, 4, bi(B::Add, 4, a.clone(), b.clone()), carry.clone()), Some((Fo::AdcA, a, b, carry))),
            _ => { let (a, b) = if op == 7 { (b, a) } else { (a, b) }; let n = un(U::Not, 4, b); (bi(B::Add, 4, bi(B::Add, 4, a.clone(), n.clone()), carry.clone()), Some((Fo::AdcA, a, n, carry))) }
        };
        let keep = !matches!(op, 8..=11);
        if s && d != 15 {
            let e = if keep { self.o.push(S::Set(TMP + 5, e)); r(TMP + 5) } else { e };
            match f { Some((o, a, b, c)) => self.fl(o, a, b, c), None => self.logic_flags(e.clone(), co) }
            if keep { self.put(d, e) }
        } else if keep { self.put(d, e) }
    }
    /// A shifted register and the bit that fell out.
    fn shift(&self, m: u32, t: u32, n: u32) -> (E, Option<E>) {
        let a = self.x(m);
        match (t, n) { (0, 0) => (a, None), (0, n) => (bi(B::Shl, 4, a.clone(), k(n as u64)), Some(bit(a, 32 - n as u64))), (1, n) => { let n = if n == 0 { 32 } else { n as u64 }; (if n == 32 { k(0) } else { bi(B::Shr, 4, a.clone(), k(n)) }, Some(bit(a, n - 1))) }
            (2, n) => { let n = if n == 0 { 32 } else { n as u64 }; (bi(B::Sar, 4, a.clone(), k(n.min(31))), Some(bit(a, n - 1))) } (_, 0) => (bi(B::Or, 4, bi(B::Shr, 4, a.clone(), k(1)), bi(B::Shl, 4, E::Cc(C::Ae, 0), k(31))), Some(bit(a, 0))), (_, n) => (bi(B::Ror, 4, a.clone(), k(n as u64)), Some(bit(a, n as u64 - 1))) }
    }
    fn shift_by(&self, m: u32, t: u32, s: u32) -> (E, Option<E>) {
        let (a, n) = (self.x(m), bi(B::And, 4, self.x(s), k(255)));
        let old = E::Cc(C::Ae, 0);
        let (v, c) = match t { 0 => (bi(B::Shl, 4, a.clone(), n.clone()), bit(bi(B::Shl, 8, a, n.clone()), 32)), 1 => (bi(B::Shr, 4, a.clone(), n.clone()), bi(B::And, 4, bi(B::Shr, 8, bi(B::Shl, 8, a, k(1)), n.clone()), k(1))), 2 => (bi(B::Sar, 4, a.clone(), n.clone()), bi(B::And, 4, bi(B::Sar, 8, bi(B::Shl, 8, un(U::Sx, 4, a), k(1)), n.clone()), k(1))), _ => { let v = bi(B::Ror, 4, a, n.clone()); (v.clone(), bit(v, 31)) } };
        (v, Some(sel(bi(B::Eq, 4, n, k(0)), old, c)))
    }
    /// Load or store `n` bytes; `s` sign-extends.
    fn mem(&mut self, load: bool, t: u32, a: E, n: u8, s: bool, base: u32) { if load { let e = ld(a, n); let e = if s && n < 4 { un(U::Zx, 4, un(U::Sx, n, e)) } else { e }; self.bx(t, e, base == 13) } else { let v = self.x(t); self.o.push(S::St(a, v, n)) } }
    /// Address, and what the base register becomes.
    fn at(&mut self, n: u32, off: E, up: bool, pre: bool, wb: bool) -> E {
        let b = if n == 15 { k(self.x(15).known().unwrap() & !3) } else { self.x(n) };
        let e = bi(if up { B::Add } else { B::Sub }, 4, b.clone(), off);
        self.o.push(S::Set(TMP, if pre { e.clone() } else { b }));
        if wb || !pre { self.o.push(S::Set(TMP + 1, e)); }
        r(TMP)
    }
    fn multi(&mut self, load: bool, n: u32, list: u32, up: bool, before: bool, wb: bool) {
        let c = list.count_ones() as i64 * 4;
        let start = match (up, before) { (true, false) => 0, (true, true) => 4, (false, true) => -c, _ => 4 - c };
        self.o.push(S::Set(TMP, self.x(n)));
        let mut at = start; let mut jump = None;
        if load && wb && list >> n & 1 == 0 { let e = self.add(r(TMP), if up { c } else { -c }); self.o.push(S::Set(n as Reg, e)) }
        for g in 0..16 { if list >> g & 1 != 0 { let a = self.add(r(TMP), at); if load { if g == 15 { jump = Some(ld(a, 4)) } else { self.o.push(S::Set(g as Reg, ld(a, 4))) } } else { let v = self.x(g); self.o.push(S::St(a, v, 4)) } at += 4 } }
        if !load && wb { let e = self.add(r(TMP), if up { c } else { -c }); self.o.push(S::Set(n as Reg, e)) }
        // The base may be gone by now, so the address was worked out from the copy.
        if let Some(e) = jump { self.bx(15, e, n == 13) }
    }
    fn call(&mut self, t: To, len: u64) { self.o.push(S::Set(14, k((self.pc + len) | self.thumb as u64))); self.o.push(S::Call(t)) }
    fn long(&mut self, op: u32, s: bool, lo: u32, hi: u32, a: u32, b: u32) {
        let sg = op & 1 != 0; let w = |e| if sg { un(U::Sx, 4, e) } else { un(U::Zx, 4, e) };
        let p = bi(B::Mul, 8, w(self.x(a)), w(self.x(b)));
        let p = if op & 2 != 0 { bi(B::Add, 8, p, bi(B::Or, 8, un(U::Zx, 4, self.x(lo)), bi(B::Shl, 8, self.x(hi), k(32)))) } else { p };
        self.o.push(S::Set(TMP, p)); self.put(lo, un(U::Zx, 4, r(TMP))); self.put(hi, bi(B::Shr, 8, r(TMP), k(32)));
        if s { self.o.push(S::Fl(0, Box::new(Fl { op: Fo::LogicC, w: 8, a: r(TMP), b: E::Cc(C::O, 0), c: E::Cc(C::B, 0) }))) }
    }
    fn s(&self, n: u32) -> E { un(U::Zx, 4, bi(B::Shr, 8, r(dr(n / 2)), k((n & 1) as u64 * 32))) }
    fn set_s(&mut self, n: u32, e: E) { let (g, h) = (dr(n / 2), (n & 1) as u64 * 32); self.o.push(S::Set(g, bi(B::Or, 8, bi(B::And, 8, r(g), k(!(D8 << h))), bi(B::Shl, 8, e, k(h))))) }
    fn f(&self, n: u32, w: u8) -> E { if w == 8 { r(dr(n)) } else { self.s(n) } }
    fn set_f(&mut self, n: u32, w: u8, e: E) { if w == 8 { self.o.push(S::Set(dr(n), e)) } else { self.set_s(n, e) } }
    /// A vector operation on 64- or 128-bit registers, which are numbered in 64-bit halves.
    fn v(&mut self, op: Vf, w: u8, n: u8, d: u32, a: u32, b: u32, imm: u64) { self.v2(op, w, n, d, a, b, imm, [n, n, n]) }
    /// `z`: size in bytes of the destination and both inputs.
    fn v2(&mut self, op: Vf, w: u8, n: u8, d: u32, a: u32, b: u32, imm: u64, z: [u8; 3]) {
        // Halves are copied to spare registers first; there are only sixteen real ones.
        let mut get = |x: u32, z: u8, t: Reg| if x == 99 { Reg::MAX } else if z == 16 { (x / 2) as Reg } else if x & 1 == 0 && z == 8 { (x / 2) as Reg } else { self.o.push(S::Set(FP + t, r(dr(x)))); t };
        let (a, b) = (get(a, z[1], 16), get(b, z[2], 17));
        if z[0] == 16 { self.o.push(S::Vec(Box::new(Vo { op, w, n, d: (d / 2) as Reg, a, b, imm }))) }
        else { self.o.push(S::Set(FP + 18, r(dr(d)))); self.o.push(S::Vec(Box::new(Vo { op, w, n, d: 18, a, b, imm }))); self.o.push(S::Set(dr(d), r(FP + 18))) }
    }
}
pub fn cond(c: u32) -> E { crate::a64::cond(c) }
fn sg(v: u32, bits: u32) -> i64 { ((v as i64) << (64 - bits)) >> (64 - bits) }

/// Translate at `pc`; `h` gives the 16-bit unit at an offset. Returns the length.
pub fn lift(pc: u64, thumb: bool, h: &dyn Fn(u64) -> Option<u32>, o: &mut Vec<S>) -> Option<u64> {
    if !thumb {
        let w = h(0)? | h(2)? << 16;
        let mut v = vec![];
        let c = w >> 28;
        let ok = a32(&mut L { o: &mut v, pc, thumb, it: false }, w).is_some();
        if !ok { v = vec![S::No(if w & 0xfff000f0 == 0xe7f000f0 { "trap".into() } else { format!("{w:08x}") })] }
        wrap(v, if c == 15 { 14 } else { c }, o);
        return Some(4);
    }
    let w = h(0)?;
    if w & 0xff00 == 0xbf00 && w & 15 != 0 { // if-then: takes the next one to four instructions with it
        let (first, m) = (w >> 4 & 15, w & 15);
        let n = 4 - m.trailing_zeros();
        let mut at = 2;
        for j in 0..n {
            let c = if j == 0 { first } else { first & !1 | m >> (4 - j) & 1 };
            let mut v = vec![];
            at += t(&mut L { o: &mut v, pc: pc + at, thumb, it: true }, &|x| h(at + x))?;
            wrap(v, c, o);
        }
        return Some(at);
    }
    t(&mut L { o, pc, thumb, it: false }, h)
}
fn wrap(v: Vec<S>, c: u32, o: &mut Vec<S>) {
    if c >= 14 || v.is_empty() { o.extend(v); return }
    if let [S::Jmp(To::At(t))] = v[..] { o.push(S::Br(cond(c), t)); return }
    o.push(S::If(cond(c), v))
}
fn t(l: &mut L, h: &dyn Fn(u64) -> Option<u32>) -> Option<u64> {
    let a = h(0)?;
    let n = l.o.len();
    if a >> 11 >= 0x1d { let b = h(2)?; if t32(l, a, b).is_none() { l.o.truncate(n); l.o.push(S::No(format!("{a:04x}{b:04x}"))) } Some(4) }
    else { if t16(l, a).is_none() { l.o.truncate(n); l.o.push(S::No(if a >> 8 == 0xde { "trap".into() } else { format!("{a:04x}") })) } Some(2) }
}
fn a32(l: &mut L, w: u32) -> Option<()> {
    let (c, n, d, s, m) = (w >> 28, w >> 16 & 15, w >> 12 & 15, w >> 8 & 15, w & 15);
    let sf = w >> 20 & 1 != 0;
    let far = |low: u64| (l.pc + 8).wrapping_add((sg(w & 0xff_ffff, 24) << 2) as u64 | low) & D8;
    if c == 15 {
        if w >> 25 == 0x7d { let t = far((w >> 23 & 2) as u64) | 1; l.call(To::At(t), 4); return Some(()) }
        if w >> 25 == 0x79 { return neon(l, w) }
        if w >> 24 == 0xf4 { return structs(l, w) }
        if w & 0xfd30_f000 == 0xf510_f000 || w & 0xfd30_f000 == 0xf710_f000 || w >> 20 == 0xf57 { return Some(()) }
        return None;
    }
    match w >> 25 & 7 {
        5 => { let t = far(0); if w >> 24 & 1 != 0 { l.call(To::At(t), 4) } else { l.o.push(S::Jmp(To::At(t))) } }
        0 if w & 0x0fff_ffd0 == 0x012f_ff10 => { let e = l.x(m); if w & 0x20 != 0 { l.o.push(S::Set(TMP, e)); l.call(To::Reg(r(TMP)), 4) } else if m == 14 { l.o.push(S::Ret) } else { l.o.push(S::Jmp(To::Reg(e))) } }
        0 if w & 0x0fff_0ff0 == 0x016f_0f10 => { let e = un(U::Clz, 4, l.x(m)); l.put(d, e) }
        0 if w & 0x0f90_0090 == 0x0100_0080 => half_mul(l, w >> 21 & 3, w >> 5 & 3, n, d, m, s)?,
        0 if w & 0x90 == 0x90 => {
            let op = w >> 5 & 3;
            if op == 0 {
                if w >> 24 & 1 != 0 { return exclusive(l, w) }
                match w >> 21 & 7 { 0 | 1 => { let p = bi(B::Mul, 4, l.x(m), l.x(s)); let e = if w >> 21 & 1 != 0 { bi(B::Add, 4, l.x(d), p) } else { p }; l.put(n, e); if sf { l.logic_flags(r(n as Reg), None) } }
                    2 => { let p = bi(B::Mul, 8, un(U::Zx, 4, l.x(m)), un(U::Zx, 4, l.x(s))); l.o.push(S::Set(TMP, bi(B::Add, 8, bi(B::Add, 8, p, un(U::Zx, 4, l.x(d))), un(U::Zx, 4, l.x(n))))); l.put(d, un(U::Zx, 4, r(TMP))); l.put(n, bi(B::Shr, 8, r(TMP), k(32))) }
                    3 => { let e = bi(B::Sub, 4, l.x(d), bi(B::Mul, 4, l.x(m), l.x(s))); l.put(n, e) }
                    x => l.long(x >> 1 & 1 | (x & 1) << 1, sf, d, n, m, s) }
                return Some(());
            }
            let off = if w >> 22 & 1 != 0 { k((w >> 4 & 0xf0 | m) as u64) } else { l.x(m) };
            let (pre, up, wb) = (w >> 24 & 1 != 0, w >> 23 & 1 != 0, w >> 21 & 1 != 0);
            let a = l.at(n, off, up, pre, wb);
            let two = !sf && op >= 2;
            if two && op == 3 { let v = l.x(d); let v2 = l.x(d + 1); l.o.push(S::St(a.clone(), v, 4)); let b = l.add(a, 4); l.o.push(S::St(b, v2, 4)) } else if !two && !sf { l.mem(false, d, a.clone(), 2, false, n) }
            if wb || !pre { l.o.push(S::Set(n as Reg, r(TMP + 1))) }
            if two && op == 2 { l.o.push(S::Set(TMP + 2, ld(r(TMP), 4))); let b = l.add(r(TMP), 4); l.put(d + 1, ld(b, 4)); l.put(d, r(TMP + 2)) }
            else if sf { l.mem(true, d, r(TMP), if op == 2 { 1 } else { 2 }, op != 1, n) }
        }
        0 | 1 => {
            let op = w >> 21 & 15;
            let imm = w >> 25 & 1 != 0;
            if !sf && matches!(op, 8..=11) {
                if imm { match op { 8 => l.put(d, k((n << 12 | w & 0xfff) as u64)), 10 => { let e = bi(B::Or, 4, bi(B::And, 4, l.x(d), k(0xffff)), k(((n << 12 | w & 0xfff) as u64) << 16)); l.put(d, e) } 9 if w & 0xf_ffff < 0xf100 => {} _ => return None } return Some(()) }
                if w & 0x0ff0_00f0 == 0x0120_0070 { return None }
                return None;
            }
            let (b, co) = if imm { let rot = s * 2; let v = (w & 255).rotate_right(rot); (k(v as u64), if rot != 0 { Some(k((v >> 31) as u64)) } else { None }) } else if w >> 4 & 1 != 0 { l.shift_by(m, w >> 5 & 3, s) } else { l.shift(m, w >> 5 & 3, w >> 7 & 31) };
            let a = l.x(n);
            // `subs pc, lr, #4` and its kind leave an interrupt.
            if d == 15 && sf && !matches!(op, 8..=11) { return None }
            l.dp(op, sf, d, a, b, co)
        }
        2 | 3 => {
            let (byte, up, pre, wb) = (w >> 22 & 1 != 0, w >> 23 & 1 != 0, w >> 24 & 1 != 0, w >> 21 & 1 != 0);
            if w >> 25 & 1 != 0 && w >> 4 & 1 != 0 { return media(l, w) }
            let off = if w >> 25 & 1 != 0 { l.shift(m, w >> 5 & 3, w >> 7 & 31).0 } else { k((w & 0xfff) as u64) };
            let a = l.at(n, off, up, pre, wb);
            if !sf { l.mem(false, d, a, if byte { 1 } else { 4 }, false, n) }
            if wb || !pre { l.o.push(S::Set(n as Reg, r(TMP + 1))) }
            if sf { l.mem(true, d, r(TMP), if byte { 1 } else { 4 }, false, n) }
        }
        4 => { if w >> 22 & 1 != 0 { return None } l.multi(sf, n, w & 0xffff, w >> 23 & 1 != 0, w >> 24 & 1 != 0, w >> 21 & 1 != 0) }
        _ => return coproc(l, w),
    }
    Some(())
}
fn half_mul(l: &mut L, op: u32, xy: u32, d: u32, a: u32, n: u32, m: u32) -> Option<()> {
    let half = |e: E, t: bool| un(U::Sx, 2, if t { bi(B::Shr, 4, e, k(16)) } else { e });
    let (x, y) = (xy & 1 != 0, xy & 2 != 0);
    match op {
        0 => { let e = bi(B::Add, 4, bi(B::Mul, 4, half(l.x(n), x), half(l.x(m), y)), l.x(a)); l.put(d, e) }
        3 => { let e = bi(B::Mul, 4, half(l.x(n), x), half(l.x(m), y)); l.put(d, e) }
        1 => { let p = un(U::Zx, 4, bi(B::Sar, 8, bi(B::Mul, 8, un(U::Sx, 4, l.x(n)), half(l.x(m), y)), k(16))); let e = if x { p } else { bi(B::Add, 4, p, l.x(a)) }; l.put(d, e) }
        _ => { let p = bi(B::Mul, 8, half(l.x(n), x), half(l.x(m), y)); l.o.push(S::Set(TMP, bi(B::Add, 8, p, bi(B::Or, 8, un(U::Zx, 4, l.x(a)), bi(B::Shl, 8, l.x(d), k(32)))))); l.put(a, un(U::Zx, 4, r(TMP))); l.put(d, bi(B::Shr, 8, r(TMP), k(32))) }
    }
    Some(())
}
fn exclusive(l: &mut L, w: u32) -> Option<()> {
    let (n, d, m) = (w >> 16 & 15, w >> 12 & 15, w & 15);
    let load = w >> 20 & 1 != 0;
    if w >> 23 & 1 == 0 { return None }
    let a = l.x(n);
    match w >> 21 & 3 { 0 => xmem(l, load, n, d, m, 4), 2 => xmem(l, load, n, d, m, 1), 3 => xmem(l, load, n, d, m, 2), _ => { l.o.push(S::Set(TMP, a)); let b = l.add(r(TMP), 4); if load { l.put(d, ld(r(TMP), 4)); l.put(d + 1, ld(b, 4)) } else { let (p, q) = (l.x(m), l.x(m + 1)); l.o.push(S::St(r(TMP), p, 4)); l.o.push(S::St(b, q, 4)); l.put(d, k(0)) } } }
    Some(())
}
fn xmem(l: &mut L, load: bool, n: u32, d: u32, m: u32, z: u8) { let a = l.x(n); if load { l.put(d, ld(a, z)) } else { let v = l.x(m); l.o.push(S::St(a, v, z)); l.put(d, k(0)) } }
fn bitfield(l: &mut L, d: u32, n: u32, lsb: u32, width: u32, kind: u32) -> Option<()> {
    if width == 0 || lsb + width > 32 { return None }
    let m = if width == 32 { D8 } else { (1 << width) - 1 };
    let e = match kind {
        0 => bi(B::Sar, 4, bi(B::Shl, 4, l.x(n), k((32 - lsb - width) as u64)), k((32 - width) as u64)), 1 => bi(B::And, 4, bi(B::Shr, 4, l.x(n), k(lsb as u64)), k(m)),
        _ => bi(B::Or, 4, bi(B::And, 4, l.x(d), k(!(m << lsb) & D8)), if n == 15 { k(0) } else { bi(B::Shl, 4, bi(B::And, 4, l.x(n), k(m)), k(lsb as u64)) }),
    };
    l.put(d, e); Some(())
}
/// Rotate, pick a byte or half, extend, and add.
fn ext(l: &mut L, d: u32, n: u32, m: u32, rot: u32, z: u8, signed: bool) { let v = bi(B::Ror, 4, l.x(m), k(rot as u64)); let v = if signed { un(U::Zx, 4, un(U::Sx, z, v)) } else { un(U::Zx, z, v) }; let e = if n == 15 { v } else { bi(B::Add, 4, l.x(n), v) }; l.put(d, e) }
fn rev(l: &mut L, d: u32, m: u32, how: u32) -> Option<()> { let a = l.x(m); let h = |a: E| bi(B::Or, 4, bi(B::And, 4, bi(B::Shr, 4, a.clone(), k(8)), k(0xff00ff)), bi(B::And, 4, bi(B::Shl, 4, a, k(8)), k(0xff00_ff00))); let e = match how { 0 => un(U::Bswap, 4, a), 1 => h(a), 2 => un(U::Rbit, 4, a), _ => un(U::Zx, 4, un(U::Sx, 2, h(a))) }; l.put(d, e); Some(()) }
fn media(l: &mut L, w: u32) -> Option<()> {
    let (n, d, s, m) = (w >> 16 & 15, w >> 12 & 15, w >> 8 & 15, w & 15);
    match (w >> 20 & 31, w >> 5 & 7) {
        (0x0a, 3) => ext(l, d, n, m, (w >> 10 & 3) * 8, 1, true), (0x0b, 3) => ext(l, d, n, m, (w >> 10 & 3) * 8, 2, true), (0x0e, 3) => ext(l, d, n, m, (w >> 10 & 3) * 8, 1, false), (0x0f, 3) => ext(l, d, n, m, (w >> 10 & 3) * 8, 2, false),
        (0x0b, 1) => return rev(l, d, m, 0), (0x0b, 5) => return rev(l, d, m, 1), (0x0f, 1) => return rev(l, d, m, 2), (0x0f, 5) => return rev(l, d, m, 3),
        (0x1a | 0x1b, 2 | 6) => return bitfield(l, d, m, w >> 7 & 31, (w >> 16 & 31) + 1, 0), (0x1e | 0x1f, 2 | 6) => return bitfield(l, d, m, w >> 7 & 31, (w >> 16 & 31) + 1, 1),
        (0x1c | 0x1d, 0 | 4) => { let lsb = w >> 7 & 31; return bitfield(l, d, m, lsb, (w >> 16 & 31).checked_sub(lsb)? + 1, 2) }
        (0x11, 0) => { let e = bi(B::DivS, 4, l.x(m), l.x(s)); l.put(n, e) } (0x13, 0) => { let e = bi(B::DivU, 4, l.x(m), l.x(s)); l.put(n, e) }
        (0x15, 0 | 1 | 6 | 7) => return high_mul(l, n, m, s, d, w >> 5 & 1 != 0, w >> 7 & 1 != 0),
        (0x08, x) if x & 1 == 0 => { let (sh, tb) = (w >> 7 & 31, w >> 6 & 1 != 0); pkh(l, d, n, m, sh, tb) }
        (0x0a | 0x0e, 1) | (0x0a | 0x0b | 0x0e | 0x0f, 0 | 2 | 4 | 6) => { let u = w >> 22 & 1 != 0; let b = w >> 16 & 31; if w >> 5 & 1 != 0 { return None } saturate(l, d, m, w >> 7 & 31, w >> 6 & 1 != 0, if u { b } else { b + 1 }, u) }
        _ => return None,
    }
    Some(())
}
fn saturate(l: &mut L, d: u32, n: u32, sh: u32, right: bool, bits: u32, u: bool) {
    let v = if right { bi(B::Sar, 4, l.x(n), k(if sh == 0 { 31 } else { sh as u64 })) } else { bi(B::Shl, 4, l.x(n), k(sh as u64)) };
    let (lo, hi) = if u { (0u64, (1u64 << bits) - 1) } else { (((1u64 << (bits - 1)) as i64).wrapping_neg() as u64 & D8, (1u64 << (bits - 1)) - 1) };
    l.o.push(S::Set(TMP, v));
    l.put(d, sel(bi(B::LtS, 4, r(TMP), k(lo)), k(lo), sel(bi(B::LtS, 4, k(hi), r(TMP)), k(hi), r(TMP))))
}
fn pkh(l: &mut L, d: u32, n: u32, m: u32, sh: u32, tb: bool) { let (hi, lo) = (0xffff_0000, 0xffff); let e = if tb { bi(B::Or, 4, bi(B::And, 4, l.x(n), k(hi)), bi(B::And, 4, bi(B::Sar, 4, l.x(m), k(if sh == 0 { 31 } else { sh as u64 })), k(lo))) } else { bi(B::Or, 4, bi(B::And, 4, l.x(n), k(lo)), bi(B::And, 4, bi(B::Shl, 4, l.x(m), k(sh as u64)), k(hi))) }; l.put(d, e) }
fn high_mul(l: &mut L, d: u32, n: u32, m: u32, a: u32, round: bool, sub: bool) -> Option<()> {
    let p = bi(B::Mul, 8, un(U::Sx, 4, l.x(n)), un(U::Sx, 4, l.x(m)));
    let e = if a == 15 { p } else { bi(if sub { B::Sub } else { B::Add }, 8, bi(B::Shl, 8, l.x(a), k(32)), p) };
    let e = if round { bi(B::Add, 8, e, k(0x8000_0000)) } else { e };
    l.put(d, bi(B::Shr, 8, e, k(32))); Some(())
}
fn t16(l: &mut L, w: u32) -> Option<()> {
    let (d, n, m, m8, i8) = (w & 7, w >> 3 & 7, w >> 6 & 7, w >> 8 & 7, (w & 255) as u64);
    let s = !l.it; let pc = l.pc + 4;
    match w >> 11 {
        0..=2 => { let (b, c) = l.shift(n, w >> 11, w >> 6 & 31); l.dp(13, s, d, k(0), b, c) }
        3 => { let b = if w >> 10 & 1 != 0 { k(m as u64) } else { l.x(m) }; let a = l.x(n); l.dp(if w >> 9 & 1 != 0 { 2 } else { 4 }, s, d, a, b, None) }
        4 => l.dp(13, s, m8, k(0), k(i8), None), 5 => { let a = l.x(m8); l.dp(10, true, 0, a, k(i8), None) } 6 => { let a = l.x(m8); l.dp(4, s, m8, a, k(i8), None) } 7 => { let a = l.x(m8); l.dp(2, s, m8, a, k(i8), None) }
        8 if w >> 10 & 1 == 0 => {
            let (a, b) = (l.x(d), l.x(n));
            match w >> 6 & 15 { 0 => l.dp(0, s, d, a, b, None), 1 => l.dp(1, s, d, a, b, None), x @ (2..=4 | 7) => { let (b, c) = l.shift_by(d, if x == 7 { 3 } else { x - 2 }, n); l.dp(13, s, d, k(0), b, c) } 5 => l.dp(5, s, d, a, b, None), 6 => l.dp(6, s, d, a, b, None), 8 => l.dp(8, true, d, a, b, None), 9 => l.dp(3, s, d, b, k(0), None), 10 => l.dp(10, true, d, a, b, None), 11 => l.dp(11, true, d, a, b, None), 12 => l.dp(12, s, d, a, b, None), 13 => { let e = bi(B::Mul, 4, a, b); l.dp(13, s, d, k(0), e, None) } 14 => l.dp(14, s, d, a, b, None), _ => l.dp(15, s, d, k(0), b, None) }
        }
        8 => {
            let (rd, rm) = (w & 7 | w >> 4 & 8, w >> 3 & 15); let (a, b) = (l.x(rd), l.x(rm));
            match w >> 8 & 3 { 0 => l.dp(4, false, rd, a, b, None), 1 => l.dp(10, true, rd, a, b, None), 2 => l.dp(13, false, rd, a, b, None), _ => if w >> 7 & 1 != 0 { l.o.push(S::Set(TMP, b)); l.call(To::Reg(r(TMP)), 2) } else if rm == 14 { l.o.push(S::Ret) } else { l.o.push(S::Jmp(To::Reg(b))) } }
        }
        9 => { let a = k((pc & !3) + i8 * 4); l.put(m8, ld(a, 4)) }
        10 | 11 => { let a = bi(B::Add, 4, l.x(n), l.x(m)); let (load, z, sx) = [(false, 4, false), (false, 2, false), (false, 1, false), (true, 1, true), (true, 4, false), (true, 2, false), (true, 1, false), (true, 2, true)][(w >> 9 & 7) as usize]; l.mem(load, d, a, z, sx, n) }
        12..=17 => { let (z, load) = [(4u8, false), (4, true), (1, false), (1, true), (2, false), (2, true)][(w >> 11) as usize - 12]; let a = l.x(n); let a = l.add(a, (w >> 6 & 31) as i64 * z as i64); l.mem(load, d, a, z, false, n) }
        18 | 19 => { let a = l.add(r(13), i8 as i64 * 4); l.mem(w >> 11 & 1 != 0, m8, a, 4, false, 0) }
        20 => l.put(m8, k((pc & !3) + i8 * 4)), 21 => { let e = l.add(r(13), i8 as i64 * 4); l.put(m8, e) }
        22 | 23 => match w >> 8 & 15 {
            0 => { let c = (w & 127) as i64 * 4; let e = l.add(r(13), if w >> 7 & 1 != 0 { -c } else { c }); l.put(13, e) }
            1 | 3 | 9 | 11 => { let t = (pc + ((w >> 9 & 1) << 6 | (w >> 3 & 31) << 1) as u64) | 1; let c = bi(if w >> 11 & 1 != 0 { B::Ne } else { B::Eq }, 4, l.x(d), k(0)); l.o.push(S::Br(c, t)) }
            2 => { let (z, sx) = [(2, true), (1, true), (2, false), (1, false)][(w >> 6 & 3) as usize]; ext(l, d, 15, n, 0, z, sx) }
            4 | 5 => l.multi(false, 13, w & 255 | (w >> 8 & 1) << 14, false, true, true), 12 | 13 => l.multi(true, 13, w & 255 | (w >> 8 & 1) << 15, true, false, true),
            10 => return rev(l, d, n, match w >> 6 & 3 { 0 => 0, 1 => 1, 3 => 3, _ => return None }), 15 if w & 15 == 0 => {} _ => return None,
        },
        24 => l.multi(false, m8, w & 255, true, false, true), 25 => l.multi(true, m8, w & 255, true, false, w >> m8 & 1 == 0),
        26 | 27 => { let c = w >> 8 & 15; if c >= 14 { return None } l.o.push(S::Br(cond(c), (pc.wrapping_add((sg(w & 255, 8) << 1) as u64) & D8) | 1)) }
        28 => l.o.push(S::Jmp(To::At((pc.wrapping_add((sg(w & 0x7ff, 11) << 1) as u64) & D8) | 1))),
        _ => return None,
    }
    Some(())
}
fn expand(k: u32) -> (u32, Option<u32>) { let b = k & 255; match k >> 8 { 0 => (b, None), 1 => (b | b << 16, None), 2 => (b << 8 | b << 24, None), 3 => (b * 0x0101_0101, None), _ => { let v = (b | 0x80).rotate_right(k >> 7 & 31); (v, Some(v >> 31)) } } }
fn t32(l: &mut L, a: u32, b: u32) -> Option<()> {
    let pc = l.pc + 4;
    let (n, t, d, m) = (a & 15, b >> 12 & 15, b >> 8 & 15, b & 15);
    let w = a << 16 | b;
    if a & 0xf800 == 0xf000 && b & 0x8000 != 0 {
        let (s, j1, j2) = (a >> 10 & 1, b >> 13 & 1, b >> 11 & 1);
        let far = |low: u32| (sg(s << 24 | (1 ^ j1 ^ s) << 23 | (1 ^ j2 ^ s) << 22 | (a & 0x3ff) << 12 | low << 1, 25)) as u64;
        if b & 0xd000 == 0xd000 { let t = (pc.wrapping_add(far(b & 0x7ff)) & D8) | 1; l.call(To::At(t), 4); return Some(()) }
        if b & 0xd001 == 0xc000 { let t = (pc & !3).wrapping_add(far(b & 0x7fe)) & D8; l.call(To::At(t), 4); return Some(()) }
        if b & 0xd000 == 0x9000 { let t = (pc.wrapping_add(far(b & 0x7ff)) & D8) | 1; l.o.push(S::Jmp(To::At(t))); return Some(()) }
        if b & 0xd000 == 0x8000 && a >> 7 & 7 != 7 { let t = (pc.wrapping_add(sg(s << 20 | j2 << 19 | j1 << 18 | (a & 0x3f) << 12 | (b & 0x7ff) << 1, 21) as u64) & D8) | 1; l.o.push(S::Br(cond(a >> 6 & 15), t)); return Some(()) }
        if a & 0xfff0 == 0xf3b0 || a & 0xfff0 == 0xf3a0 { return Some(()) } // barriers, hints
        return None;
    }
    let i12 = (a >> 10 & 1) << 11 | (b >> 12 & 7) << 8 | b & 255;
    let sf = a >> 4 & 1 != 0;
    // The two-register form of T32's operation numbers, as A32's.
    let two = |l: &mut L, op: u32, b2: E, co: Option<E>| -> Option<()> {
        let x = l.x(n);
        let (op, d) = match (op, n, d) { (0, _, 15) if sf => (8, 0), (4, _, 15) if sf => (9, 0), (8, _, 15) if sf => (11, 0), (13, _, 15) if sf => (10, 0), (0, ..) => (0, d), (1, ..) => (14, d), (2, 15, _) => (13, d), (2, ..) => (12, d), (3, 15, _) => (15, d), (3, ..) => (16, d), (4, ..) => (1, d), (8, ..) => (4, d), (10, ..) => (5, d), (11, ..) => (6, d), (13, ..) => (2, d), (14, ..) => (3, d), _ => return None };
        l.dp(op, sf, d, x, b2, co); Some(())
    };
    if a & 0xf800 == 0xf000 {
        if a & 0x200 == 0 { let (v, c) = expand(i12); return two(l, a >> 5 & 15, k(v as u64), c.map(|c| k(c as u64))) }
        let (lsb, x) = ((b >> 12 & 7) << 2 | b >> 6 & 3, b & 31);
        match a >> 4 & 31 {
            0 | 10 => { let base = if n == 15 { k(pc & !3) } else { l.x(n) }; let e = l.add(base, if a >> 7 & 1 != 0 { -(i12 as i64) } else { i12 as i64 }); l.put(d, e) }
            4 => l.put(d, k((n << 12 | i12) as u64)), 12 => { let e = bi(B::Or, 4, bi(B::And, 4, l.x(d), k(0xffff)), k(((n << 12 | i12) as u64) << 16)); l.put(d, e) }
            20 => return bitfield(l, d, n, lsb, x + 1, 0), 28 => return bitfield(l, d, n, lsb, x + 1, 1), 22 => return bitfield(l, d, n, lsb, x.checked_sub(lsb)? + 1, 2),
            16 | 18 => { if a >> 5 & 1 != 0 && lsb == 0 { return None } saturate(l, d, n, lsb, a >> 5 & 1 != 0, x + 1, false) } 24 | 26 => { if a >> 5 & 1 != 0 && lsb == 0 { return None } saturate(l, d, n, lsb, a >> 5 & 1 != 0, x, true) }
            _ => return None,
        }
        return Some(());
    }
    if a & 0xfe00 == 0xea00 { // shifted register
        if a >> 5 & 15 == 6 { pkh(l, d, n, m, (b >> 12 & 7) << 2 | b >> 6 & 3, b >> 5 & 1 != 0); return Some(()) }
        let (v, c) = l.shift(m, b >> 4 & 3, (b >> 12 & 7) << 2 | b >> 6 & 3);
        return two(l, a >> 5 & 15, v, c);
    }
    if a & 0xfe00 == 0xf800 {
        let (load, z, sx) = (sf, [1u8, 2, 4, 0][(a >> 5 & 3) as usize], a >> 8 & 1 != 0);
        if z == 0 { return None }
        if t == 15 && load && z != 4 { return Some(()) } // prefetch
        let i8 = k((b & 255) as u64);
        let (at, wb) = if n == 15 { (k(if a & 0x80 != 0 { (pc & !3) + (b & 0xfff) as u64 } else { (pc & !3) - (b & 0xfff) as u64 }), false) }
            else if a & 0x80 != 0 { let x = l.x(n); (l.add(x, (b & 0xfff) as i64), false) }
            else if b & 0x800 == 0 { if b >> 6 & 63 != 0 { return None } (bi(B::Add, 4, l.x(n), bi(B::Shl, 4, l.x(m), k((b >> 4 & 3) as u64))), false) }
            else { let (p, u, w) = (b >> 10 & 1 != 0, b >> 9 & 1 != 0, b >> 8 & 1 != 0); if p && u && w { return None } (l.at(n, i8, u, p, w), w || !p) };
        if !load { l.mem(false, t, at, z, false, n); if wb { l.o.push(S::Set(n as Reg, r(TMP + 1))) } } else { if wb { l.o.push(S::Set(n as Reg, r(TMP + 1))) } l.mem(true, t, at, z, sx, n) }
        return Some(());
    }
    if a & 0xfe40 == 0xe800 { let up = a >> 7 & 3 == 1; if !up && a >> 7 & 3 != 2 { return None } l.multi(sf, n, b, up, !up, a >> 5 & 1 != 0); return Some(()) }
    if a & 0xfe40 == 0xe840 {
        if a & 0xfff0 == 0xe8d0 && b & 0xffe0 == 0xf000 { // jump table
            let half = b >> 4 & 1 != 0; let base = if n == 15 { k(pc) } else { l.x(n) };
            let at = bi(B::Add, 4, base, bi(B::Shl, 4, l.x(m), k(half as u64)));
            l.o.push(S::Jmp(To::Reg(bi(B::Or, 4, bi(B::Add, 4, k(pc), bi(B::Shl, 4, ld(at, if half { 2 } else { 1 }), k(1))), k(1))))); return Some(());
        }
        let (p, u, wb) = (a >> 8 & 1 != 0, a >> 7 & 1 != 0, a >> 5 & 1 != 0);
        if !p && !wb { // exclusive
            if u { let z = match b >> 4 & 15 { 4 | 12 => 1, 5 | 13 => 2, 8 | 10 | 14 => 4, 9 | 11 | 15 => 1, 7 => { l.o.push(S::Set(TMP, l.x(n))); let q = l.add(r(TMP), 4); if sf { l.put(t, ld(r(TMP), 4)); l.put(d, ld(q, 4)) } else { let (x, y) = (l.x(t), l.x(d)); l.o.push(S::St(r(TMP), x, 4)); l.o.push(S::St(q, y, 4)); l.put(m, k(0)) } return Some(()) } _ => return None }; if matches!(b >> 4 & 15, 9 | 11 | 15) { return None } if sf { let e = ld(l.x(n), z); l.put(t, e) } else { let v = l.x(t); let at = l.x(n); l.o.push(S::St(at, v, z)); if matches!(b >> 4 & 15, 4 | 5) || b >> 4 & 15 >= 12 { l.put(m, k(0)) } } return Some(()) }
            let x = l.x(n); let at = l.add(x, (b & 255) as i64 * 4); if sf { l.put(t, ld(at, 4)) } else { let v = l.x(t); l.o.push(S::St(at, v, 4)); l.put(d, k(0)) } return Some(());
        }
        let at = l.at(n, k((b & 255) as u64 * 4), u, p, wb); let q = l.add(at.clone(), 4);
        if sf { l.o.push(S::Set(TMP + 2, ld(at, 4))); l.o.push(S::Set(TMP + 3, ld(q, 4))); if wb { l.o.push(S::Set(n as Reg, r(TMP + 1))) } l.put(t, r(TMP + 2)); l.put(d, r(TMP + 3)) } else { let (x, y) = (l.x(t), l.x(d)); l.o.push(S::St(at, x, 4)); l.o.push(S::St(q, y, 4)); if wb { l.o.push(S::Set(n as Reg, r(TMP + 1))) } }
        return Some(());
    }
    if a & 0xef00 == 0xef00 { return neon(l, 0xf200_0000 | (a >> 12 & 1) << 24 | w & 0xff_ffff) }
    if a & 0xff10 == 0xf900 || a & 0xff10 == 0xf920 || a & 0xff00 == 0xf900 { return structs(l, 0xf400_0000 | w & 0xff_ffff) }
    if a & 0xec00 == 0xec00 { if a >> 12 & 1 != 0 { return None } return coproc(l, w) }
    if a & 0xff80 == 0xfa00 && b & 0xf0f0 == 0xf000 { let (v, c) = l.shift_by(n, a >> 5 & 3, m); l.dp(13, sf, d, k(0), v, c); return Some(()) }
    if a & 0xff80 == 0xfa00 && b & 0xf080 == 0xf080 { let (z, sx) = match a >> 4 & 7 { 0 => (2, true), 1 => (2, false), 4 => (1, true), 5 => (1, false), _ => return None }; ext(l, d, n, m, (b >> 4 & 3) * 8, z, sx); return Some(()) }
    if a & 0xfff0 == 0xfa90 && b & 0xf0c0 == 0xf080 { return rev(l, d, m, b >> 4 & 3) }
    if a & 0xfff0 == 0xfab0 && b & 0xf0f0 == 0xf080 { let e = un(U::Clz, 4, l.x(m)); l.put(d, e); return Some(()) }
    if a & 0xff80 == 0xfb00 {
        match (a >> 4 & 7, b >> 4 & 15) { (0, 0) => { let p = bi(B::Mul, 4, l.x(n), l.x(m)); let e = if t == 15 { p } else { bi(B::Add, 4, l.x(t), p) }; l.put(d, e) } (0, 1) => { let e = bi(B::Sub, 4, l.x(t), bi(B::Mul, 4, l.x(n), l.x(m))); l.put(d, e) }
            (1, x) if x < 4 => { let xy = x >> 1 & 1 | (x & 1) << 1; return half_mul(l, if t == 15 { 3 } else { 0 }, xy, d, t, n, m) } (3, x) if x < 2 => return half_mul(l, 1, x << 1 | (t == 15) as u32, d, t, n, m), (5, x) if x < 2 => return high_mul(l, d, n, m, t, x == 1, false), (6, x) if x < 2 => return high_mul(l, d, n, m, t, x == 1, true), _ => return None }
        return Some(());
    }
    if a & 0xff80 == 0xfb80 {
        match (a >> 4 & 7, b >> 4 & 15) { (0, 0) => l.long(1, false, t, d, n, m), (2, 0) => l.long(0, false, t, d, n, m), (4, 0) => l.long(3, false, t, d, n, m), (6, 0) => l.long(2, false, t, d, n, m), (1, 15) => { let e = bi(B::DivS, 4, l.x(n), l.x(m)); l.put(d, e) } (3, 15) => { let e = bi(B::DivU, 4, l.x(n), l.x(m)); l.put(d, e) }
            (6, 6) => { let p = bi(B::Mul, 8, un(U::Zx, 4, l.x(n)), un(U::Zx, 4, l.x(m))); l.o.push(S::Set(TMP, bi(B::Add, 8, bi(B::Add, 8, p, un(U::Zx, 4, l.x(t))), un(U::Zx, 4, l.x(d))))); l.put(t, un(U::Zx, 4, r(TMP))); l.put(d, bi(B::Shr, 8, r(TMP), k(32))) }
            (4, x) if x >> 2 == 2 => return half_mul(l, 2, x >> 1 & 1 | (x & 1) << 1, d, t, n, m), _ => return None }
        return Some(());
    }
    None
}
fn vimm(i: u32, w: u8) -> u64 { crate::a64::fimm(i, w) }
/// Floating point and register moves, the same in both encodings.
fn coproc(l: &mut L, w: u32) -> Option<()> {
    let cp = w >> 8 & 15;
    if w & 0x0fff_0fff == 0x0e1d_0f70 { l.put(w >> 12 & 15, r(TMP + 15)); return Some(()) } // thread pointer
    if w & 0x0f10_0010 == 0x0e00_0010 && cp == 15 { return Some(()) } // barriers
    if cp != 10 && cp != 11 { return None }
    let z = if cp == 11 { 8u8 } else { 4 };
    let reg = |hi: u32, x: u32| if z == 8 { hi << 4 | x } else { x << 1 | hi };
    let (d, n, m) = (reg(w >> 22 & 1, w >> 12 & 15), reg(w >> 7 & 1, w >> 16 & 15), reg(w >> 5 & 1, w & 15));
    let rn = w >> 16 & 15; let rt = w >> 12 & 15;
    if w >> 25 & 7 == 6 {
        let (p, u, wb, load) = (w >> 24 & 1 != 0, w >> 23 & 1 != 0, w >> 21 & 1 != 0, w >> 20 & 1 != 0);
        let c = (w & 255) as i64 * 4;
        if !p && !u { // two core registers at once
            if w & 0x0fe0_00d0 != 0x0c40_0010 { return None }
            if z == 8 { if load { l.put(rt, un(U::Zx, 4, r(dr(m)))); l.put(rn, bi(B::Shr, 8, r(dr(m)), k(32))) } else { let e = bi(B::Or, 8, un(U::Zx, 4, l.x(rt)), bi(B::Shl, 8, l.x(rn), k(32))); l.o.push(S::Set(dr(m), e)) } }
            else if load { let (a, b) = (l.s(m), l.s(m + 1)); l.put(rt, a); l.put(rn, b) } else { let (a, b) = (l.x(rt), l.x(rn)); l.set_s(m, a); l.set_s(m + 1, b) }
            return Some(());
        }
        let base = if rn == 15 { k(l.x(15).known().unwrap() & !3) } else { l.x(rn) };
        if p && !wb { let a = l.add(base, if u { c } else { -c }); if load { l.set_f(d, z, ld(a, z)) } else { let v = l.f(d, z); l.o.push(S::St(a, v, z)) } return Some(()) }
        let count = if z == 8 { (w & 255) / 2 } else { w & 255 };
        l.o.push(S::Set(TMP, base)); let start = if u { 0 } else { -c };
        for i in 0..count { let a = l.add(r(TMP), start + (i * z as u32) as i64); if load { l.set_f(d + i, z, ld(a, z)) } else { let v = l.f(d + i, z); l.o.push(S::St(a, v, z)) } }
        if wb { let e = l.add(r(TMP), if u { c } else { -c }); l.o.push(S::Set(rn as Reg, e)) }
        return Some(());
    }
    if w >> 24 & 15 != 14 { return None }
    if w >> 4 & 1 != 0 { // one core register
        let load = w >> 20 & 1 != 0;
        if z == 4 { match w >> 21 & 7 { 0 => { let g = (rn << 1) | w >> 7 & 1; if load { let e = l.s(g); l.put(rt, e) } else { let e = l.x(rt); l.set_s(g, e) } } 7 if load && rn == 1 => if rt == 15 { l.o.push(S::Fl(0, Box::new(Fl { op: Fo::FCmpA, w: 8, a: r(TMP + 6), b: r(TMP + 7), c: k(0) }))) } else { return None }, 7 if load => return None, 7 => {} _ => return None } return Some(()) }
        let g = (w >> 7 & 1) << 4 | rn;
        if !load && w >> 23 & 1 != 0 { let e = l.x(rt); let sz: u8 = match (w >> 22 & 1, w >> 5 & 1) { (0, 0) => 4, (0, 1) => 2, (1, 0) => 1, _ => return None }; l.o.push(S::Set(FP + 16, e)); let q = w >> 21 & 1 != 0; l.o.push(S::Vec(Box::new(Vo { op: Vf::Dup, w: sz, n: 16, d: 17, a: 16, b: Reg::MAX, imm: 0 }))); l.o.push(S::Set(dr(g), r(FP + 17))); if q { l.o.push(S::Set(dr(g + 1), r(FP + 17))) } return Some(()) }
        let op = (w >> 21 & 3) << 2 | w >> 5 & 3; let (sz, i) = if op & 8 != 0 { (1u8, op & 7) } else if op & 1 != 0 { (2, op >> 1 & 3) } else { (4, op >> 2) }; let sh = i as u64 * sz as u64 * 8;
        if load { let e = bi(B::Shr, 8, r(dr(g)), k(sh)); l.put(rt, if w >> 23 & 1 != 0 || sz == 4 { un(U::Zx, sz, e) } else { un(U::Zx, 4, un(U::Sx, sz, e)) }) } else { let e = bi(B::Or, 8, bi(B::And, 8, r(dr(g)), k(!(mask(sz) << sh))), bi(B::Shl, 8, un(U::Zx, sz, l.x(rt)), k(sh))); l.o.push(S::Set(dr(g), e)) }
        return Some(());
    }
    let (a, b, c) = (l.f(n, z), l.f(m, z), l.f(d, z)); let neg = |e| un(U::FNeg, z, e);
    let o6 = w >> 6 & 1 != 0;
    let e = match (w >> 23 & 1) << 2 | w >> 20 & 3 {
        0 => bi(B::FAdd, z, c, { let p = bi(B::FMul, z, a, b); if o6 { neg(p) } else { p } }), 1 => bi(B::FAdd, z, neg(c), { let p = bi(B::FMul, z, a, b); if o6 { neg(p) } else { p } }),
        2 => { let p = bi(B::FMul, z, a, b); if o6 { neg(p) } else { p } } 3 => bi(if o6 { B::FSub } else { B::FAdd }, z, a, b), 4 if !o6 => bi(B::FDiv, z, a, b),
        5 => E::Fma(z, Box::new([if o6 { a } else { neg(a) }, b, neg(c)])).pipe_neg(z, o6), 6 => E::Fma(z, Box::new([if o6 { neg(a) } else { a }, b, c])),
        7 if !o6 => k(vimm((w >> 12 & 0xf0) | w & 15, z)),
        7 => {
            let t = w >> 7 & 1 != 0; let sreg = |hi: u32, x: u32| x << 1 | hi;
            match w >> 16 & 15 {
                0 => if t { un(U::FAbs, z, b) } else { b }, 1 => if t { un(U::FSqrt, z, b) } else { neg(b) },
                4 | 5 => { let b = if w >> 16 & 1 != 0 { k(0) } else { b }; let (p, q) = if z == 4 { (un(U::FF(8), 4, c), un(U::FF(8), 4, b)) } else { (c, b) }; l.o.push(S::Set(TMP + 6, p)); l.o.push(S::Set(TMP + 7, q)); return Some(()) }
                7 => { if z == 4 { let d = (w >> 22 & 1) << 4 | w >> 12 & 15; l.o.push(S::Set(dr(d), un(U::FF(8), 4, b))) } else { l.set_s(sreg(w >> 22 & 1, w >> 12 & 15), un(U::FF(4), 8, b)) } return Some(()) }
                8 => { let s = l.s(sreg(w >> 5 & 1, w & 15)); un(if t { U::SF(z) } else { U::UF(z) }, 4, s) }
                x @ (12 | 13) => { if !t { return None } l.set_s(sreg(w >> 22 & 1, w >> 12 & 15), un(if x == 13 { U::FS(4) } else { U::FU(4) }, z, b)); return Some(()) }
                6 => if t { un(U::FTrunc, z, b) } else { un(U::FNear, z, b) }, 10 | 11 | 14 | 15 => { // fixed point
                    let bits = if t { 32 } else { 16 }; let frac = bits - ((w & 15) << 1 | w >> 5 & 1) as i32; let u = w >> 16 & 1 != 0; let sc = |v: f64| k(if z == 4 { (v as f32).to_bits() as u64 } else { v.to_bits() }); if bits != 32 { return None }
                    if w >> 18 & 1 == 0 { bi(B::FDiv, z, un(if u { U::UF(z) } else { U::SF(z) }, 4, c), sc(2f64.powi(frac))) } else { un(if u { U::FU(4) } else { U::FS(4) }, z, bi(B::FMul, z, c, sc(2f64.powi(frac)))) } }
                _ => return None,
            }
        }
        _ => return None,
    };
    l.set_f(d, z, e);
    Some(())
}
trait PipeNeg { fn pipe_neg(self, z: u8, flip: bool) -> E; }
/// fnms and fnma differ only in the sign of the product, which is already in place.
impl PipeNeg for E { fn pipe_neg(self, _: u8, _: bool) -> E { if let E::Fma(z, x) = self { let [a, b, c] = *x; let a = match a { E::Un(U::FNeg, _, i) => *i, a => un(U::FNeg, z, a) }; E::Fma(z, Box::new([a, b, c])) } else { self } } }
fn neon(l: &mut L, w: u32) -> Option<()> {
    use Vf::*;
    let (d, n, m) = ((w >> 22 & 1) << 4 | w >> 12 & 15, (w >> 7 & 1) << 4 | w >> 16 & 15, (w >> 5 & 1) << 4 | w & 15);
    let (u, q, sz, op, o1) = (w >> 24 & 1 != 0, w >> 6 & 1 != 0, w >> 20 & 3, w >> 8 & 15, w >> 4 & 1 != 0);
    let z = if q { 16u8 } else { 8 }; let s = !u; let e = 1u8 << sz;
    if q && w >> 23 & 1 == 0 && (d | n | m) & 1 != 0 { return None }
    if w >> 23 & 1 == 0 {
        if op >= 12 { if sz & 1 != 0 { return None } let hi = sz & 2 != 0; let o = match (op, o1, u, hi) { (12, true, false, false) => FMla, (12, true, false, true) => FMls, (13, false, false, false) => FAdd, (13, false, false, true) => FSub, (13, false, true, false) => FAddP, (13, false, true, true) => FAbd, (13, true, true, false) => FMul, (14, false, false, false) => FEq, (14, false, true, false) => FGe, (14, false, true, true) => FGt, (15, false, false, false) => FMax, (15, false, false, true) => FMin,
            (13, true, false, x) => { l.v2(FMul, 4, z, 38, n, m, 0, [16, z, z]); l.v2(if x { FSub } else { FAdd }, 4, z, d, d, 38, 0, [z, z, 16]); return Some(()) } _ => return None }; l.v(o, 4, z, d, n, m, 0); return Some(()) }
        let o = match (op, o1) { (0, false) => HAdd(s), (0, true) => QAdd(s), (1, false) => RHAdd(s), (1, true) => { let o = match (u, sz) { (false, 0) => And, (false, 1) => Bic, (false, 2) => Or, (false, _) => Orn, (true, 0) => Eor, (true, 1) => Bsl, (true, 2) => Bit, _ => Bif }; l.v(o, 1, z, d, n, m, 0); return Some(()) }
            (2, true) => QSub(s), (3, false) => Gt(s), (3, true) => Ge(s), (4, false) => { l.v(Shl(s), e, z, d, m, n, 0); return Some(()) } (6, false) => Max(s), (6, true) => Min(s), (7, false) => Abd(s), (7, true) => Aba(s), (8, false) => if u { Sub } else { Add }, (8, true) => if u { Eq } else { Tst }, (9, false) => if u { Mls } else { Mla }, (9, true) => if u { Pmul } else { Mul }, (10, false) => MaxP(s), (10, true) => MinP(s), (11, true) if s => AddP, _ => return None };
        l.v(o, e, z, d, n, m, 0); return Some(());
    }
    if o1 { // shifts and constants
        let i6 = w >> 16 & 63; let long = w >> 7 & 1 != 0;
        if i6 >> 3 == 0 && !long {
            let (c, o5) = (op, w >> 5 & 1 != 0); let i = ((w >> 24 & 1) << 7 | (w >> 16 & 7) << 4 | w & 15) as u64;
            let (v, how) = match c { 0..=7 => { let x = i << (8 * (c >> 1)); (x | x << 32, c & 1) } 8..=11 => { let x = i << (8 * (c >> 1 & 1)); (x * 0x0001_0001_0001_0001, c & 1) } 12 | 13 => { let x = if c == 12 { i << 8 | 0xff } else { i << 16 | 0xffff }; (x | x << 32, 0) } 14 if !o5 => (i * 0x0101_0101_0101_0101, 2), 14 => ((0..8).fold(0, |v, b| if i >> b & 1 != 0 { v | 0xffu64 << (b * 8) } else { v }), 2), _ => { if o5 { return None } let x = vimm(i as u32, 4); (x | x << 32, 2) } };
            for g in 0..if q { 2 } else { 1 } { let g = dr(d + g); let e = match (how, o5) { (1, false) => bi(B::Or, 8, r(g), k(v)), (1, true) => bi(B::And, 8, r(g), k(!v)), (0, true) => k(!v), _ => k(v) }; l.o.push(S::Set(g, e)) }
            return Some(());
        }
        let i7 = (long as u32) << 6 | i6; let e = 1u8 << (i7.ilog2() - 3); let bits = e as u64 * 8; let (right, left) = (bits * 2 - i7 as u64, i7 as u64 - bits);
        match op {
            0 => l.v(ShrI(s), e, z, d, m, 99, right), 1 => l.v(SraI(s), e, z, d, m, 99, right), 2 => l.v(RShrI(s), e, z, d, m, 99, right), 3 => l.v(RSraI(s), e, z, d, m, 99, right), 4 if u => l.v(Sri, e, z, d, m, 99, right), 5 => l.v(if u { Sli } else { ShlI }, e, z, d, m, 99, left),
            8 => { let o = match (u, q) { (false, false) => Shrn, (false, true) => RShrn, (true, false) => QShrun, _ => return None }; l.v2(o, e, 8, d, m, 99, right, [8, 16, 8]) } 9 if !q => l.v2(QShrn(s), e, 8, d, m, 99, right, [8, 16, 8]), 10 if !q => l.v2(ShllI(s), e, 16, d, m, 99, left, [16, 8, 8]),
            14 | 15 => { if e != 4 { return None } return None } _ => return None,
        }
        return Some(());
    }
    if sz == 3 {
        if !u { l.v(Ext, 1, z, d, n, m, op as u64); return Some(()) }
        if w >> 10 & 3 == 2 { let c = (w >> 8 & 3) + 1; let tbx = q; // table look-up over 64-bit registers
            for g in 0..c { let t = 20 + (g / 2) as Reg; l.o.push(S::Set(FP + t + if g & 1 != 0 { HI } else { 0 }, r(dr(n + g)))) } if c & 1 != 0 { return None }
            l.o.push(S::Set(FP + 17, r(dr(m)))); l.o.push(S::Set(FP + 18, r(dr(d)))); l.o.push(S::Vec(Box::new(Vo { op: if tbx { Tbx(c as u8 / 2) } else { Tbl(c as u8 / 2) }, w: 1, n: 8, d: 18, a: 20, b: 17, imm: 0 }))); l.o.push(S::Set(dr(d), r(FP + 18))); return Some(()) }
        if w >> 7 & 31 == 24 { let i = w >> 16 & 15; let e = 1u8 << i.trailing_zeros().min(3); if e == 8 { return None } l.o.push(S::Set(FP + 16, r(dr(m)))); l.o.push(S::Vec(Box::new(Vo { op: Dup, w: e, n: 16, d: 17, a: 16, b: Reg::MAX, imm: (i >> (e.trailing_zeros() + 1)) as u64 }))); l.o.push(S::Set(dr(d), r(FP + 17))); if q { l.o.push(S::Set(dr(d + 1), r(FP + 17))) } return Some(()) }
        if w >> 11 & 1 != 0 { return None }
        let (o, e) = (w >> 7 & 15, 1u8 << (w >> 18 & 3)); let low = o & 1 != 0;
        let op = match w >> 16 & 3 {
            0 => match o { 0 => Rev(8), 1 => Rev(4), 2 => Rev(2), 4 | 5 => AddLP(!low), 8 => Cls, 9 => Clz, 10 => Cnt, 11 => Not, 12 | 13 => AdaLP(!low), _ => return None },
            1 => match (o & 7, o & 8 != 0) { (0, false) => Gt0, (1, false) => Ge0, (2, false) => Eq0, (3, false) => Le0, (4, false) => Lt0, (6, false) => Abs, (7, false) => Neg, (0, true) => FGt0, (1, true) => FGe0, (2, true) => FEq0, (3, true) => FLe0, (4, true) => FLt0, (6, true) => FAbs, (7, true) => FNeg, _ => return None },
            2 => match o { 0 => { for g in 0..if q { 2 } else { 1 } { l.o.push(S::Set(TMP, r(dr(d + g)))); l.o.push(S::Set(dr(d + g), r(dr(m + g)))); l.o.push(S::Set(dr(m + g), r(TMP))) } return Some(()) }
                1..=3 => { let (a, b) = [(Trn1, Trn2), (Uzp1, Uzp2), (Zip1, Zip2)][o as usize - 1]; l.v2(a, e, z, 38, d, m, 0, [16, z, z]); l.v(b, e, z, m, d, m, 0); if q { l.o.push(S::Set(dr(d), r(dr(38)))); l.o.push(S::Set(dr(d + 1), r(dr(39)))) } else { l.o.push(S::Set(dr(d), r(dr(38)))) } return Some(()) }
                4 => { l.v2(if q { QXtun } else { Xtn }, e, 8, d, m, 99, 0, [8, 16, 8]); return Some(()) } 5 => { l.v2(QXtn(!q), e, 8, d, m, 99, 0, [8, 16, 8]); return Some(()) } 6 if !q => { l.v2(Shll, e, 16, d, m, 99, 0, [16, 8, 8]); return Some(()) } _ => return None },
            _ => match o { 12 => CvtSF, 13 => CvtUF, 14 => CvtFS, 15 => CvtFU, _ => return None },
        };
        l.v(op, e, z, d, m, 99, 0); return Some(());
    }
    if !q { // unlike sizes
        let o = match op { 0 => AddL(s), 1 => AddW(s), 2 => SubL(s), 3 => SubW(s), 4 if s => AddHn, 5 => AbaL(s), 6 if s => SubHn, 7 => AbdL(s), 8 => MlaL(s), 10 => MlsL(s), 12 => MulL(s), _ => return None };
        let zs = match o { AddW(_) | SubW(_) => [16, 16, 8], AddHn | SubHn => [8, 16, 16], _ => [16, 8, 8] };
        l.v2(o, e, 16, d, n, m, 0, zs); return Some(());
    }
    // By one element.
    let (g, i) = if sz == 1 { (m & 7, (m >> 3) & 3) } else if sz == 2 { (m & 15, m >> 4) } else { return None };
    l.o.push(S::Set(FP + 16, r(dr(g)))); l.o.push(S::Vec(Box::new(Vo { op: Dup, w: e, n: 16, d: 19, a: 16, b: Reg::MAX, imm: i as u64 })));
    let z = if u { 16 } else { 8 };
    match op { 0 => l.v2(Mla, e, z, d, n, 38, 0, [z, z, 16]), 4 => l.v2(Mls, e, z, d, n, 38, 0, [z, z, 16]), 8 => l.v2(Mul, e, z, d, n, 38, 0, [z, z, 16]), 9 => l.v2(FMul, 4, z, d, n, 38, 0, [z, z, 16]), 2 => l.v2(MlaL(s), e, 16, d, n, 38, 0, [16, 8, 16]), 6 => l.v2(MlsL(s), e, 16, d, n, 38, 0, [16, 8, 16]), 10 => l.v2(MulL(s), e, 16, d, n, 38, 0, [16, 8, 16]), _ => return None }
    Some(())
}
fn structs(l: &mut L, w: u32) -> Option<()> {
    let (d, n, m, load) = ((w >> 22 & 1) << 4 | w >> 12 & 15, w >> 16 & 15, w & 15, w >> 21 & 1 != 0);
    if w >> 20 & 1 != 0 { return None }
    l.o.push(S::Set(TMP, l.x(n)));
    let at = |o: u32| bi(B::Add, 4, r(TMP), k(o as u64));
    let mv = |l: &mut L, t: u32, i: u32, w: u8, a: E| { let (g, s) = (dr(t & 31), (i * w as u32 * 8) as u64); if load { let e = ld(a, w); l.o.push(S::Set(g, if w == 8 { e } else { bi(B::Or, 8, bi(B::And, 8, r(g), k(!(mask(w) << s))), bi(B::Shl, 8, e, k(s))) })) } else { l.o.push(S::St(a, bi(B::Shr, 8, r(g), k(s)), w)) } };
    let total;
    if w >> 23 & 1 == 0 {
        let (each, group, gap) = match w >> 8 & 15 { 7 => (1, 1, 1), 10 => (2, 1, 1), 6 => (3, 1, 1), 2 => (4, 1, 1), 8 => (1, 2, 1), 9 => (1, 2, 2), 3 => (2, 2, 2), 4 => (1, 3, 1), 5 => (1, 3, 2), 0 => (1, 4, 1), 1 => (1, 4, 2), _ => return None };
        let e = 1u8 << (w >> 6 & 3); total = each * group * 8;
        if group == 1 { for g in 0..each { mv(l, d + g, 0, 8, at(g * 8)) } } else { for r in 0..each { for i in 0..8 / e as u32 { for g in 0..group { mv(l, d + r + g * gap, i, e, at(((r * 8 / e as u32 + i) * group + g) * e as u32)) } } } }
    } else {
        let (sz, group) = (w >> 10 & 3, (w >> 8 & 3) + 1);
        if sz == 3 { if !load { return None } let e = 1u8 << (w >> 6 & 3); let t = w >> 5 & 1; total = group * e as u32; for g in 0..group { l.o.push(S::Set(FP + 16, ld(at(g * e as u32), e))); l.o.push(S::Vec(Box::new(Vo { op: Vf::Dup, w: e, n: 16, d: 17, a: 16, b: Reg::MAX, imm: 0 }))); if group == 1 { for h in 0..=t { l.o.push(S::Set(dr(d + h), r(FP + 17))) } } else { l.o.push(S::Set(dr(d + g * (1 + t)), r(FP + 17))) } } }
        else { let e = 1u8 << sz; let ix = w >> 4 & 15; let i = ix >> (sz + 1); let gap = if sz > 0 && ix >> sz & 1 != 0 { 2 } else { 1 }; total = group * e as u32; for g in 0..group { mv(l, d + g * gap, i, e, at(g * e as u32)) } }
    }
    if m != 15 { let e = if m == 13 { at(total) } else { bi(B::Add, 4, r(TMP), l.x(m)) }; l.o.push(S::Set(n as Reg, e)) }
    Some(())
}
