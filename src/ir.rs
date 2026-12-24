//! A small common language for machine instructions. Each processor's code is translated into it once;
//! the sandbox runs it and the decompiler turns it into C. Every value is 64 bits wide. An operation
//! names how many low bytes of its inputs it uses, and leaves zeros above its result.
//!
//! Registers: 0..32 general, 32..64 the low half of each vector register, 64..96 the high half,
//! 96..112 scratch within one instruction, 112..128 a processor's special registers, 128..192 more
//! vector halves, 256.. made by the decompiler.
pub type Reg = u32;
pub const FP: Reg = 32;
pub const HI: Reg = 32;
pub const TMP: Reg = 96;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum U {
    Neg, Not, Zx, Sx, Clz, Ctz, Pop, Bswap, Rbit, Clo,
    FNeg, FAbs, FSqrt, FFloor, FCeil, FTrunc, FNear, FAway,
    /// Signed or unsigned integer of the operation's width to a float of the given width.
    SF(u8), UF(u8),
    /// Float of the operation's width to an integer of the given width, rounding to zero and clamping.
    FS(u8), FU(u8),
    /// The same as x86 does it: anything out of range becomes the most negative number.
    FX(u8),
    /// Float to float of the given width.
    FF(u8),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum B {
    Add, Sub, Mul, MulHS, MulHU, MulHSU, DivS, DivU, RemS, RemU, And, Or, Xor, Shl, Shr, Sar, Ror,
    Eq, Ne, LtS, LeS, LtU, LeU,
    FAdd, FSub, FMul, FDiv, FMin, FMax, FMinN, FMaxN, FMinX, FMaxX, FEq, FLt, FLe, FUno, FSgn(u8),
}
impl B {
    pub fn test(self) -> bool { matches!(self, B::Eq | B::Ne | B::LtS | B::LeS | B::LtU | B::LeU | B::FEq | B::FLt | B::FLe | B::FUno) }
    pub fn float(self) -> bool { matches!(self, B::FAdd | B::FSub | B::FMul | B::FDiv | B::FMin | B::FMax | B::FMinN | B::FMaxN | B::FMinX | B::FMaxX | B::FEq | B::FLt | B::FLe | B::FUno | B::FSgn(_)) }
}
/// What a processor's condition codes say. `B` ("below") is the borrow of a subtraction, so ARM's
/// carry is its opposite; translation takes care of that.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum C { Z, Nz, S, Ns, O, No, P, Np, B, Ae, Be, A, L, Ge, Le, G, /** PowerPC's own "less" and "greater" bits, and their opposites. */ Cl, Ncl, Cg, Ncg }
impl C {
    pub fn not(self) -> C { use C::*; match self { Z => Nz, Nz => Z, S => Ns, Ns => S, O => No, No => O, P => Np, Np => P, B => Ae, Ae => B, Be => A, A => Be, L => Ge, Ge => L, Le => G, G => Le, Cl => Ncl, Ncl => Cl, Cg => Ncg, Ncg => Cg } }
}
/// The operation that last set the condition codes.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Fo {
    Sub, Add,
    /// ARM's addition: `B` is "no carry".
    AddA,
    /// Sign and zero of `a`; no borrow, no overflow.
    Logic,
    /// The same, as ARM64 leaves it: "borrow" set.
    LogicA,
    /// The same with `c` as the borrow and `b` as overflow.
    LogicC,
    /// With a carry or borrow in `c`.
    Adc, Sbb, AdcA,
    /// x86's float compare and ARM's.
    FCmp, FCmpA,
    /// PowerPC's compares: signed, unsigned, float; and its four bits given in `a`.
    CmpS, CmpU, FCmpP, Cr,
    /// Taken from the upper byte of ax, bit by bit.
    Ah,
    /// The four bits N Z B V are given in `a`.
    Bits,
}
#[derive(Clone, PartialEq, Debug)]
pub struct Fl { pub op: Fo, pub w: u8, pub a: E, pub b: E, pub c: E }
#[derive(Clone, PartialEq, Debug)]
pub enum E {
    K(u64),
    R(Reg),
    Ld(Box<E>, u8),
    Un(U, u8, Box<E>),
    Bi(B, u8, Box<E>, Box<E>),
    /// Condition, value if true, value if false.
    Sel(Box<E>, Box<E>, Box<E>),
    Cc(C, u8),
    /// Condition codes of a known operation.
    Of(C, Box<Fl>),
    /// a * b + c in one rounding.
    Fma(u8, Box<[E; 3]>),
    /// Two-word dividend: (signed, remainder), width, high, low, divisor.
    Div2(bool, bool, u8, Box<[E; 3]>),
    /// Something only the decompiler makes: the address of a local, a call's result, an intrinsic.
    Name(String, Vec<E>),
}
#[derive(Clone, PartialEq, Debug)]
pub enum To { At(u64), Reg(E) }
#[derive(Clone, PartialEq, Debug)]
pub enum S {
    Set(Reg, E),
    St(E, E, u8),
    Fl(u8, Box<Fl>),
    Call(To),
    Jmp(To),
    /// Go to the address when the condition holds, otherwise carry on.
    Br(E, u64),
    Ret,
    If(E, Vec<S>),
    Vec(Box<Vo>),
    /// An instruction with no translation.
    No(String),
}
/// One vector instruction on whole registers: `n` bytes wide with elements of `w` bytes.
#[derive(Clone, PartialEq, Debug)]
pub struct Vo { pub op: Vf, pub w: u8, pub n: u8, pub d: Reg, pub a: Reg, pub b: Reg, pub imm: u64 }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vf {
    And, Bic, Or, Orn, Eor, Bsl, Bit, Bif, Add, Sub, Mul, Mla, Mls, Neg, Abs, Not, Rbit, Cnt, Clz, Cls,
    HAdd(bool), RHAdd(bool), QAdd(bool), QSub(bool), Gt(bool), Ge(bool), Tst, Eq, Shl(bool), Max(bool), Min(bool), Abd(bool), Aba(bool),
    MaxP(bool), MinP(bool), AddP, Pmul,
    Gt0, Ge0, Eq0, Le0, Lt0, Rev(u8), AddLP(bool), AdaLP(bool), Xtn, QXtn(bool), QXtun, Shll,
    /// Widening: result elements are twice `w`; `imm` 1 takes the upper halves of the inputs.
    AddL(bool), AddW(bool), SubL(bool), SubW(bool), AbaL(bool), AbdL(bool), MlaL(bool), MlsL(bool), MulL(bool), AddHn, SubHn,
    AddLV(bool), MaxV(bool), MinV(bool), AddV,
    ShrI(bool), SraI(bool), RShrI(bool), RSraI(bool), Sri, ShlI, Sli, Shrn, RShrn, QShrn(bool), QShrun, ShllI(bool),
    Uzp1, Uzp2, Trn1, Trn2, Zip1, Zip2, Ext, Tbl(u8), Tbx(u8), Dup, Ins(u8), DupG, InsG(u8),
    FAdd, FSub, FMul, FDiv, FMla, FMls, FMax, FMin, FMaxN, FMinN, FAddP, FAbd, FEq, FGe, FGt, FNeg, FAbs, FSqrt, FGt0, FGe0, FEq0, FLe0, FLt0,
    CvtSF, CvtUF, CvtFS, CvtFU, CvtN, CvtL,
}

// Building --------------------------------------------------------------------------------------------
pub fn mask(w: u8) -> u64 { if w >= 8 { u64::MAX } else { (1 << (w as u32 * 8)) - 1 } }
pub fn sx(v: u64, w: u8) -> i64 { let s = 64 - w.min(8) as u32 * 8; ((v << s) as i64) >> s }
pub fn k(v: u64) -> E { E::K(v) }
pub fn r(n: Reg) -> E { E::R(n) }
impl E {
    pub fn zx4(self) -> E { un(U::Zx, 4, self) }
    pub fn known(&self) -> Option<u64> { if let E::K(v) = self { Some(*v) } else { None } }
    /// Is everything above the low `w` bytes zero already?
    pub fn fits(&self, w: u8) -> bool {
        w >= 8 || match self {
            E::K(v) => *v <= mask(w), E::Ld(_, n) => *n <= w, E::Cc(..) | E::Of(..) => true,
            E::Un(U::SF(n) | U::UF(n) | U::FS(n) | U::FU(n) | U::FX(n) | U::FF(n), ..) => *n <= w,
            E::Un(U::Sx, ..) => false, E::Un(U::Clz | U::Ctz | U::Pop | U::Clo, ..) => true, E::Un(_, n, _) => *n <= w,
            E::Bi(o, n, a, b) => o.test() || *n <= w || *o == B::And && (a.fits(w) || b.fits(w)), E::Sel(_, a, b) => a.fits(w) && b.fits(w),
            E::Fma(n, _) | E::Div2(_, _, n, _) => *n <= w, E::R(_) | E::Name(..) => false,
        }
    }
    /// Give each direct part to `f`.
    pub fn parts(&self, f: &mut dyn FnMut(&E)) {
        match self { E::K(_) | E::R(_) | E::Cc(..) => {} E::Ld(a, _) | E::Un(_, _, a) => f(a), E::Bi(_, _, a, b) => { f(a); f(b) } E::Sel(a, b, c) => { f(a); f(b); f(c) } E::Of(_, l) => { f(&l.a); f(&l.b); f(&l.c) } E::Fma(_, x) | E::Div2(_, _, _, x) => x.iter().for_each(f), E::Name(_, v) => v.iter().for_each(f) }
    }
    pub fn parts_mut(&mut self, f: &mut dyn FnMut(&mut E)) {
        match self { E::K(_) | E::R(_) | E::Cc(..) => {} E::Ld(a, _) | E::Un(_, _, a) => f(a), E::Bi(_, _, a, b) => { f(a); f(b) } E::Sel(a, b, c) => { f(a); f(b); f(c) } E::Of(_, l) => { f(&mut l.a); f(&mut l.b); f(&mut l.c) } E::Fma(_, x) | E::Div2(_, _, _, x) => x.iter_mut().for_each(f), E::Name(_, v) => v.iter_mut().for_each(f) }
    }
    pub fn has(&self, f: &dyn Fn(&E) -> bool) -> bool { if f(self) { return true } let mut y = false; self.parts(&mut |p| y = y || p.has(f)); y }
    pub fn size(&self) -> usize { let mut n = 1; self.parts(&mut |p| n += p.size()); n }
}
pub fn un(o: U, w: u8, a: E) -> E {
    if let E::K(v) = a && !matches!(o, U::SF(_) | U::UF(_) | U::FS(_) | U::FU(_) | U::FX(_) | U::FF(_) | U::FSqrt) { return k(un_op(o, w, v)) }
    match (o, &a) {
        (U::Zx, _) if a.fits(w) => return a,
        (U::Zx, E::Bi(b @ (B::Add | B::Sub | B::Mul | B::And | B::Or | B::Xor | B::Shl), n, x, y)) if *n > w && (*b != B::Shl || matches!(**y, E::K(s) if s < w as u64 * 8)) => return bi(*b, w, (**x).clone(), (**y).clone()),
        (U::Zx, E::Un(U::Sx | U::Zx, n, x)) if *n >= w => return un(U::Zx, w, (**x).clone()),
        (U::Zx, E::Un(m @ (U::Neg | U::Not), n, x)) if *n > w => return un(*m, w, (**x).clone()),
        (U::Sx, E::Un(U::Zx, n, x)) if *n >= w => return un(U::Sx, w, (**x).clone()),
        (U::Sx, E::Un(U::Sx, n, _)) if *n <= w => return a,
        (U::Not, E::Un(U::Not, n, x)) if *n == w => return un(U::Zx, w, (**x).clone()),
        _ => {}
    }
    E::Un(o, w, Box::new(a))
}
pub fn bi(o: B, w: u8, a: E, b: E) -> E {
    if let (E::K(x), E::K(y)) = (&a, &b) && !o.float() && let Some(v) = bi_op(o, w, *x, *y) { return k(v) }
    // Constants on the right.
    if matches!(a, E::K(_)) && matches!(o, B::Add | B::Mul | B::And | B::Or | B::Xor | B::Eq | B::Ne) { return bi(o, w, b, a) }
    if let E::K(c) = b {
        let c = c & mask(w);
        match (o, c) {
            (B::Sub, _) if c != 0 => return bi(B::Add, w, a, k(c.wrapping_neg() & mask(w))),
            (B::Add | B::Sub | B::Or | B::Xor | B::Shl | B::Shr | B::Sar | B::Ror, 0) | (B::Mul | B::DivU | B::DivS, 1) => return un(U::Zx, w, a),
            (B::And | B::Mul, 0) => return k(0),
            (B::And, _) if c == mask(w) => return un(U::Zx, w, a),
            (B::And, 0xff) => return un(U::Zx, 1, a), (B::And, 0xffff) => return un(U::Zx, 2, a), (B::And, 0xffff_ffff) => return un(U::Zx, 4, a),
            (B::Xor, _) if c == mask(w) => return un(U::Not, w, a),
            _ => {}
        }
        if let E::Bi(p, n, x, y) = &a && *n == w && let E::K(d) = **y {
            match (o, *p) {
                (B::Add, B::Add) => return bi(B::Add, w, (**x).clone(), k(c.wrapping_add(d) & mask(w))),
                (B::And, B::And) => return bi(B::And, w, (**x).clone(), k(c & d)),
                (B::Shl, B::Shl) | (B::Shr, B::Shr) if c + d < w as u64 * 8 => return bi(o, w, (**x).clone(), k(c + d)),
                (B::Eq | B::Ne, B::Add) => return bi(o, w, (**x).clone(), k(c.wrapping_sub(d) & mask(w))),
                _ => {}
            }
        }
        // Constants wider than the operation carry nothing.
        if c != b.known().unwrap() && !matches!(o, B::Shl | B::Shr | B::Sar | B::Ror) { return bi(o, w, a, k(c)) }
    }
    if a == b && !a.has(&|e| matches!(e, E::Ld(..) | E::Name(..))) { match o { B::Xor | B::Sub => return k(0), B::And | B::Or => return un(U::Zx, w, a), _ => {} } }
    E::Bi(o, w, Box::new(a), Box::new(b))
}
pub fn sel(c: E, a: E, b: E) -> E { match c { E::K(0) => b, E::K(_) => a, _ if a == b => a, _ => E::Sel(Box::new(c), Box::new(a), Box::new(b)) } }
pub fn ld(a: E, w: u8) -> E { E::Ld(Box::new(a), w) }
/// 1 when `c` is 0.
pub fn not(c: E) -> E {
    match c {
        E::Bi(B::Eq, w, a, b) => E::Bi(B::Ne, w, a, b), E::Bi(B::Ne, w, a, b) => E::Bi(B::Eq, w, a, b),
        E::Bi(B::LtS, w, a, b) => bi(B::LeS, w, *b, *a), E::Bi(B::LeS, w, a, b) => bi(B::LtS, w, *b, *a), E::Bi(B::LtU, w, a, b) => bi(B::LeU, w, *b, *a), E::Bi(B::LeU, w, a, b) => bi(B::LtU, w, *b, *a),
        E::Cc(c, s) => E::Cc(c.not(), s), E::Of(c, l) => E::Of(c.not(), l), E::K(v) => k((v == 0) as u64),
        E::Bi(B::And, w, a, b) if truth(&a) && truth(&b) => bi(B::Or, w, not(*a), not(*b)), E::Bi(B::Or, w, a, b) if truth(&a) && truth(&b) => bi(B::And, w, not(*a), not(*b)),
        c => bi(B::Eq, 8, c, k(0)),
    }
}
/// Is this always 0 or 1?
pub fn truth(e: &E) -> bool { match e { E::Bi(o, _, a, b) => o.test() || matches!(o, B::And | B::Or | B::Xor) && truth(a) && truth(b), E::Cc(..) | E::Of(..) | E::K(0 | 1) => true, E::Un(U::Zx, _, a) => truth(a), E::Sel(_, a, b) => truth(a) && truth(b), _ => false } }

// Working out -----------------------------------------------------------------------------------------
fn f(v: u64, w: u8) -> f64 { if w == 4 { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) } }
/// Processors return one fixed "not a number" for new ones; x86 marks it negative, the others do not.
fn t(v: f64, w: u8) -> u64 { if w == 4 { (v as f32).to_bits() as u64 } else { v.to_bits() } }
pub fn un_op(o: U, w: u8, a: u64) -> u64 {
    let m = mask(w); let (v, bits) = (a & m, w as u32 * 8);
    match o {
        U::Neg => v.wrapping_neg() & m, U::Not => !v & m, U::Zx => v, U::Sx => sx(a, w) as u64,
        U::Clz => (v.leading_zeros() - (64 - bits)) as u64, U::Ctz => v.trailing_zeros().min(bits) as u64, U::Pop => v.count_ones() as u64,
        U::Clo => ((!v & m).leading_zeros() - (64 - bits)) as u64,
        U::Bswap => v.swap_bytes() >> (64 - bits), U::Rbit => v.reverse_bits() >> (64 - bits),
        U::FNeg => v ^ 1 << (bits - 1), U::FAbs => v & !(1 << (bits - 1)),
        U::FSqrt => if w == 4 { f32::from_bits(v as u32).sqrt().to_bits() as u64 } else { f64::from_bits(v).sqrt().to_bits() },
        U::FFloor => t(f(v, w).floor(), w), U::FCeil => t(f(v, w).ceil(), w), U::FTrunc => t(f(v, w).trunc(), w), U::FNear => t(f(v, w).round_ties_even(), w), U::FAway => t(f(v, w).round(), w),
        U::SF(n) => { let x = sx(a, w); if n == 4 { (x as f32).to_bits() as u64 } else { (x as f64).to_bits() } }
        U::UF(n) => if n == 4 { (v as f32).to_bits() as u64 } else { (v as f64).to_bits() },
        U::FS(n) => { let x = f(v, w); (if n == 4 { x as i32 as u32 as u64 } else { x as i64 as u64 }) & mask(n) }
        U::FU(n) => { let x = f(v, w); if n == 4 { x as u32 as u64 } else { x as u64 } }
        U::FX(n) => { let x = f(v, w).trunc(); let lim = if n == 4 { 2147483648.0 } else { 9223372036854775808.0 }; (if x >= -lim && x < lim { x as i64 as u64 } else if n == 4 { 0x8000_0000 } else { 1 << 63 }) & mask(n) }
        U::FF(n) => match (w, n) { (4, 8) => (f32::from_bits(v as u32) as f64).to_bits(), (8, 4) => (f64::from_bits(v) as f32).to_bits() as u64, (2, _) => t(half(v as u16), n), _ => v },
    }
}
pub fn half(h: u16) -> f64 { let (s, e, m) = (h >> 15, (h >> 10 & 31) as i32, (h & 1023) as f64); let v = if e == 31 { if m == 0.0 { f64::INFINITY } else { f64::NAN } } else if e == 0 { m * 2f64.powi(-24) } else { (1024.0 + m) * 2f64.powi(e - 25) }; if s != 0 { -v } else { v } }
/// None for a division the processor has no answer for; each processor decides what that means.
pub fn bi_op(o: B, w: u8, a: u64, b: u64) -> Option<u64> {
    let m = mask(w); let (x, y, bits) = (a & m, b & m, w as u32 * 8);
    let (p, q) = (sx(a, w), sx(b, w));
    let fl = |g: fn(f64, f64) -> f64, h: fn(f32, f32) -> f32| if w == 4 { h(f32::from_bits(x as u32), f32::from_bits(y as u32)).to_bits() as u64 } else { g(f64::from_bits(x), f64::from_bits(y)).to_bits() };
    let (fx, fy) = (f(x, w), f(y, w));
    Some(match o {
        B::Add => x.wrapping_add(y) & m, B::Sub => x.wrapping_sub(y) & m, B::Mul => x.wrapping_mul(y) & m,
        B::MulHU => ((x as u128 * y as u128) >> bits) as u64 & m, B::MulHS => ((p as i128 * q as i128) >> bits) as u64 & m, B::MulHSU => ((p as i128 * y as i128) >> bits) as u64 & m,
        B::DivU => x.checked_div(y)?, B::RemU => x.checked_rem(y)?, B::DivS => if q == 0 { return None } else { p.wrapping_div(q) as u64 & m }, B::RemS => if q == 0 { return None } else { p.wrapping_rem(q) as u64 & m },
        B::And => x & y, B::Or => x | y, B::Xor => x ^ y,
        B::Shl => x.checked_shl(b.min(64) as u32).unwrap_or(0) & m, B::Shr => x.checked_shr(b.min(64) as u32).unwrap_or(0), B::Sar => (p >> b.min(63)) as u64 & m,
        B::Ror => { let n = (b % bits as u64) as u32; if n == 0 { x } else { (x >> n | x << (bits - n)) & m } }
        B::Eq => (x == y) as u64, B::Ne => (x != y) as u64, B::LtS => (p < q) as u64, B::LeS => (p <= q) as u64, B::LtU => (x < y) as u64, B::LeU => (x <= y) as u64,
        B::FAdd => fl(|a, b| a + b, |a, b| a + b), B::FSub => fl(|a, b| a - b, |a, b| a - b), B::FMul => fl(|a, b| a * b, |a, b| a * b), B::FDiv => fl(|a, b| a / b, |a, b| a / b),
        // ARM: a "not a number" wins. The `N` forms: a number wins. The `X` forms, x86: the second wins unless the first is strictly better.
        B::FMin => if fx.is_nan() { x } else if fy.is_nan() { y } else if fx < fy || fx == fy && fx.is_sign_negative() { x } else { y },
        B::FMax => if fx.is_nan() { x } else if fy.is_nan() { y } else if fx > fy || fx == fy && fy.is_sign_negative() { x } else { y },
        B::FMinN => if fx.is_nan() { y } else if fy.is_nan() { x } else if fx < fy || fx == fy && fx.is_sign_negative() { x } else { y },
        B::FMaxN => if fx.is_nan() { y } else if fy.is_nan() { x } else if fx > fy || fx == fy && fy.is_sign_negative() { x } else { y },
        B::FMinX => if fx < fy { x } else { y }, B::FMaxX => if fx > fy { x } else { y },
        B::FEq => (fx == fy) as u64, B::FLt => (fx < fy) as u64, B::FLe => (fx <= fy) as u64, B::FUno => (fx.is_nan() || fy.is_nan()) as u64,
        B::FSgn(n) => { let s = 1u64 << (bits - 1); x & !s | match n { 0 => y & s, 1 => !y & s, _ => (x ^ y) & s } }
    })
}
/// Zero, sign, borrow, overflow, parity.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Bits { pub z: bool, pub s: bool, pub b: bool, pub v: Option<bool>, pub p: bool }
pub fn bits(o: Fo, w: u8, a: u64, b: u64, c: u64) -> Bits {
    let m = mask(w); let (x, y, c) = (a & m, b & m, c & 1);
    let top = |v: u64| v >> (w as u32 * 8 - 1) & 1 != 0;
    let of = |r: u64, b: bool, v: bool| Bits { z: r == 0, s: top(r), b, v: Some(v), p: (r as u8).count_ones() % 2 == 0 };
    let add = |c: u64| { let r = x.wrapping_add(y).wrapping_add(c) & m; (r, (x as u128 + y as u128 + c as u128) > m as u128, top((x ^ r) & (y ^ r))) };
    match o {
        Fo::Sub | Fo::Sbb => { let c = if o == Fo::Sbb { c } else { 0 }; let r = x.wrapping_sub(y).wrapping_sub(c) & m; of(r, (x as u128) < y as u128 + c as u128, top((x ^ y) & (x ^ r))) }
        Fo::Add => { let (r, k, v) = add(0); of(r, k, v) } Fo::Adc => { let (r, k, v) = add(c); of(r, k, v) }
        Fo::AddA => { let (r, k, v) = add(0); of(r, !k, v) } Fo::AdcA => { let (r, k, v) = add(c); of(r, !k, v) }
        Fo::Logic => of(x, false, false), Fo::LogicA => of(x, true, false), Fo::LogicC => of(x, c != 0, y & 1 != 0),
        Fo::FCmp => { let (p, q) = (f(x, w), f(y, w)); let u = p.is_nan() || q.is_nan(); Bits { z: u || p == q, s: false, b: u || p < q, v: Some(false), p: u } }
        Fo::FCmpA => { let (p, q) = (f(x, w), f(y, w)); let u = p.is_nan() || q.is_nan(); Bits { z: p == q, s: p < q, b: p < q, v: Some(u), p: false } }
        Fo::CmpS => { let (p, q) = (sx(a, w), sx(b, w)); Bits { z: p == q, s: p < q, b: p > q, v: Some(false), p: false } }
        Fo::CmpU => Bits { z: x == y, s: x < y, b: x > y, v: Some(false), p: false },
        Fo::FCmpP => { let (p, q) = (f(x, w), f(y, w)); Bits { z: p == q, s: p < q, b: p > q, v: Some(false), p: p.is_nan() || q.is_nan() } }
        Fo::Cr => Bits { s: a & 8 != 0, b: a & 4 != 0, z: a & 2 != 0, p: a & 1 != 0, v: Some(false) },
        Fo::Ah => Bits { s: a & 0x80 != 0, z: a & 0x40 != 0, p: a & 4 != 0, b: a & 1 != 0, v: Some(false) },
        Fo::Bits => Bits { s: a & 8 != 0, z: a & 4 != 0, b: a & 2 != 0, v: Some(a & 1 != 0), p: false },
    }
}
impl Bits {
    /// None when it depends on something not modelled.
    pub fn is(self, c: C) -> Option<bool> { let v = self.v; Some(match c { C::Z => self.z, C::Nz => !self.z, C::S => self.s, C::Ns => !self.s, C::O => v?, C::No => !v?, C::P => self.p, C::Np => !self.p, C::B => self.b, C::Ae => !self.b, C::Be => self.b || self.z, C::A => !self.b && !self.z, C::L => self.s != v?, C::Ge => self.s == v?, C::Le => self.z || self.s != v?, C::G => !self.z && self.s == v?, C::Cl => self.s, C::Ncl => !self.s, C::Cg => self.b, C::Ncg => !self.b }) }
}

/// One vector instruction. `c` is the old value of the destination.
pub fn vec(o: &Vo, a: u128, b: u128, c: u128) -> Option<u128> {
    use Vf::*;
    let (w, n) = (o.w as usize, o.n as usize);
    let bits = w as u32 * 8;
    let m = mask(o.w);
    let at = |v: u128, w: usize, i: usize| (v >> (i * w * 8)) as u64 & mask(w as u8);
    let sg = |s: bool, v: u64, w: usize| if s { sx(v, w as u8) as i128 } else { v as i128 };
    let lanes = |w: usize, n: usize, g: &dyn Fn(usize) -> u64| (0..n / w).fold(0u128, |r, i| r | ((g(i) & mask(w as u8)) as u128) << (i * w * 8));
    let each = |g: &dyn Fn(u64, u64, u64) -> u64| lanes(w, n, &|i| g(at(a, w, i), at(b, w, i), at(c, w, i)));
    let all = |y: bool| if y { u64::MAX } else { 0 };
    let clamp = |v: i128, s: bool, w: usize| -> u64 { let b = w as u32 * 8; (if s { v.clamp(-(1i128 << (b - 1)), (1i128 << (b - 1)) - 1) } else { v.clamp(0, (1i128 << b) - 1) }) as u64 };
    let up = if o.imm & 1 != 0 { 8 / w } else { 0 };
    let fl = |g: B| each(&|x, y, _| bi_op(g, o.w, x, y).unwrap());
    // Widening operations read half as many elements, from the half `imm` names.
    let wide = |g: &dyn Fn(u64, u64, u64) -> i128, s: bool| { let _ = s; lanes(w * 2, 16, &|i| g(at(a, w, i + up), at(b, w, i + up), at(c, w * 2, i)) as u64) };
    // Narrowing ones fill half and, with `imm`'s top bit, keep the lower half of the destination.
    let narrow = |g: &dyn Fn(usize) -> u64| { let r = lanes(w, 8, g); if o.imm >> 63 != 0 { r << 64 | c & u64::MAX as u128 } else { r } };
    let pair = |i: usize, v: &dyn Fn(u64, u64) -> u64| { let h = n / w / 2; let (s, j) = if i < h { (a, i) } else { (b, i - h) }; v(at(s, w, j * 2), at(s, w, j * 2 + 1)) };
    let sh = (o.imm & 0xff) as u32;
    let trim = |v: u128| if n >= 16 { v } else { v & ((1u128 << (n * 8)) - 1) };
    Some(match o.op {
        And => trim(a & b), Bic => trim(a & !b), Or => trim(a | b), Orn => trim(a | !b), Eor => trim(a ^ b), Bsl => trim(c & a | !c & b), Bit => trim(b & a | !b & c), Bif => trim(b & c | !b & a), Not => trim(!a),
        Add => each(&|x, y, _| x.wrapping_add(y)), Sub => each(&|x, y, _| x.wrapping_sub(y)), Mul => each(&|x, y, _| x.wrapping_mul(y)), Mla => each(&|x, y, z| z.wrapping_add(x.wrapping_mul(y))), Mls => each(&|x, y, z| z.wrapping_sub(x.wrapping_mul(y))),
        Neg => each(&|x, _, _| x.wrapping_neg()), Abs => each(&|x, _, _| sx(x, o.w).unsigned_abs()), Rbit => each(&|x, _, _| un_op(U::Rbit, o.w, x)), Cnt => each(&|x, _, _| x.count_ones() as u64), Clz => each(&|x, _, _| un_op(U::Clz, o.w, x)), Cls => each(&|x, _, _| { let x = if top_bit(x, o.w) { !x & m } else { x }; un_op(U::Clz, o.w, x) - 1 }),
        HAdd(s) => each(&|x, y, _| ((sg(s, x, w) + sg(s, y, w)) >> 1) as u64), RHAdd(s) => each(&|x, y, _| ((sg(s, x, w) + sg(s, y, w) + 1) >> 1) as u64),
        QAdd(s) => each(&|x, y, _| clamp(sg(s, x, w) + sg(s, y, w), s, w)), QSub(s) => each(&|x, y, _| clamp(sg(s, x, w) - sg(s, y, w), s, w)),
        Gt(s) => each(&|x, y, _| all(sg(s, x, w) > sg(s, y, w))), Ge(s) => each(&|x, y, _| all(sg(s, x, w) >= sg(s, y, w))), Tst => each(&|x, y, _| all(x & y != 0)), Eq => each(&|x, y, _| all(x == y)),
        Shl(s) => each(&|x, y, _| { let q = y as i8 as i32; if q >= 0 { x.checked_shl(q as u32).filter(|_| (q as u32) < bits).unwrap_or(0) } else { (sg(s, x, w) >> (-q).min(127)) as u64 } }),
        Max(s) => each(&|x, y, _| if sg(s, x, w) > sg(s, y, w) { x } else { y }), Min(s) => each(&|x, y, _| if sg(s, x, w) < sg(s, y, w) { x } else { y }),
        Abd(s) => each(&|x, y, _| (sg(s, x, w) - sg(s, y, w)).unsigned_abs() as u64), Aba(s) => each(&|x, y, z| z.wrapping_add((sg(s, x, w) - sg(s, y, w)).unsigned_abs() as u64)),
        MaxP(s) => lanes(w, n, &|i| pair(i, &|x, y| if sg(s, x, w) > sg(s, y, w) { x } else { y })), MinP(s) => lanes(w, n, &|i| pair(i, &|x, y| if sg(s, x, w) < sg(s, y, w) { x } else { y })), AddP => if n == 8 && w == 8 { (at(a, 8, 0).wrapping_add(at(a, 8, 1))) as u128 } else { lanes(w, n, &|i| pair(i, &|x, y| x.wrapping_add(y))) },
        Pmul => each(&|x, y, _| (0..8).fold(0, |r, i| if y >> i & 1 != 0 { r ^ x << i } else { r })),
        Gt0 => each(&|x, _, _| all(sx(x, o.w) > 0)), Ge0 => each(&|x, _, _| all(sx(x, o.w) >= 0)), Eq0 => each(&|x, _, _| all(x == 0)), Le0 => each(&|x, _, _| all(sx(x, o.w) <= 0)), Lt0 => each(&|x, _, _| all(sx(x, o.w) < 0)),
        Rev(g) => { let k = g as usize / w; lanes(w, n, &|i| at(a, w, i / k * k + (k - 1 - i % k))) }
        AddLP(s) => lanes(w * 2, n, &|i| (sg(s, at(a, w, i * 2), w) + sg(s, at(a, w, i * 2 + 1), w)) as u64), AdaLP(s) => lanes(w * 2, n, &|i| (sg(s, at(a, w, i * 2), w) + sg(s, at(a, w, i * 2 + 1), w)) as u64 + at(c, w * 2, i)),
        Xtn => narrow(&|i| at(a, w * 2, i)), QXtn(s) => narrow(&|i| clamp(sg(s, at(a, w * 2, i), w * 2), s, w)), QXtun => narrow(&|i| clamp(sg(true, at(a, w * 2, i), w * 2), false, w)), Shll => wide(&|x, _, _| (x << bits) as i128, false),
        AddL(s) => wide(&|x, y, _| sg(s, x, w) + sg(s, y, w), s), SubL(s) => wide(&|x, y, _| sg(s, x, w) - sg(s, y, w), s), AddW(s) => lanes(w * 2, 16, &|i| at(a, w * 2, i).wrapping_add(sg(s, at(b, w, i + up), w) as u64)), SubW(s) => lanes(w * 2, 16, &|i| at(a, w * 2, i).wrapping_sub(sg(s, at(b, w, i + up), w) as u64)),
        AbdL(s) => wide(&|x, y, _| (sg(s, x, w) - sg(s, y, w)).abs(), s), AbaL(s) => wide(&|x, y, z| z as i128 + (sg(s, x, w) - sg(s, y, w)).abs(), s), MulL(s) => wide(&|x, y, _| sg(s, x, w) * sg(s, y, w), s), MlaL(s) => wide(&|x, y, z| z as i128 + sg(s, x, w) * sg(s, y, w), s), MlsL(s) => wide(&|x, y, z| z as i128 - sg(s, x, w) * sg(s, y, w), s),
        AddHn => narrow(&|i| at(a, w * 2, i).wrapping_add(at(b, w * 2, i)) >> bits), SubHn => narrow(&|i| at(a, w * 2, i).wrapping_sub(at(b, w * 2, i)) >> bits),
        AddV => (0..n / w).fold(0u64, |r, i| r.wrapping_add(at(a, w, i))) as u128 & m as u128, AddLV(s) => ((0..n / w).fold(0i128, |r, i| r + sg(s, at(a, w, i), w)) as u64 & mask(w as u8 * 2)) as u128,
        MaxV(s) => (0..n / w).map(|i| at(a, w, i)).max_by_key(|x| sg(s, *x, w))? as u128, MinV(s) => (0..n / w).map(|i| at(a, w, i)).min_by_key(|x| sg(s, *x, w))? as u128,
        ShrI(s) => each(&|x, _, _| (sg(s, x, w) >> sh) as u64), SraI(s) => each(&|x, _, z| z.wrapping_add((sg(s, x, w) >> sh) as u64)), RShrI(s) => each(&|x, _, _| ((sg(s, x, w) + (1i128 << (sh - 1))) >> sh) as u64), RSraI(s) => each(&|x, _, z| z.wrapping_add(((sg(s, x, w) + (1i128 << (sh - 1))) >> sh) as u64)),
        Sri => each(&|x, _, z| { let k = if sh >= bits { 0 } else { m >> sh }; x.checked_shr(sh).filter(|_| sh < bits).unwrap_or(0) | z & !k }), ShlI => each(&|x, _, _| x << sh), Sli => each(&|x, _, z| x << sh | z & ((1u64 << sh) - 1)),
        Shrn => narrow(&|i| at(a, w * 2, i) >> sh), RShrn => narrow(&|i| ((at(a, w * 2, i) as u128 + (1u128 << (sh - 1))) >> sh) as u64), QShrn(s) => narrow(&|i| clamp(sg(s, at(a, w * 2, i), w * 2) >> sh, s, w)), QShrun => narrow(&|i| clamp(sg(true, at(a, w * 2, i), w * 2) >> sh, false, w)),
        ShllI(s) => { let up = if o.imm >> 63 != 0 { 8 / w } else { 0 }; lanes(w * 2, 16, &|i| (sg(s, at(a, w, i + up), w) << sh) as u64) }
        Uzp1 | Uzp2 => { let h = n / w / 2; let q = (o.op == Uzp2) as usize; lanes(w, n, &|i| if i < h { at(a, w, i * 2 + q) } else { at(b, w, (i - h) * 2 + q) }) }
        Trn1 | Trn2 => { let q = (o.op == Trn2) as usize; lanes(w, n, &|i| if i % 2 == 0 { at(a, w, i + q) } else { at(b, w, i - 1 + q) }) }
        Zip1 | Zip2 => { let q = if o.op == Zip2 { n / w / 2 } else { 0 }; lanes(w, n, &|i| at(if i % 2 == 0 { a } else { b }, w, i / 2 + q)) }
        Ext => lanes(1, n, &|i| { let j = i + o.imm as usize; if j < n { at(a, 1, j) } else { at(b, 1, j - n) } }),
        Dup => { let v = at(a, w, o.imm as usize); lanes(w, n, &|_| v) }
        Ins(i) => { let s = i as usize * w * 8; c & !((m as u128) << s) | (at(a, w, o.imm as usize) as u128) << s }
        FAdd => fl(B::FAdd), FSub => fl(B::FSub), FMul => fl(B::FMul), FDiv => fl(B::FDiv), FMax => fl(B::FMax), FMin => fl(B::FMin), FMaxN => fl(B::FMaxN), FMinN => fl(B::FMinN),
        FMla | FMls => each(&|x, y, z| fma(o.w, if o.op == FMls { un_op(U::FNeg, o.w, x) } else { x }, y, z)),
        FAddP => if n == w * 2 && o.b == o.a && o.imm == 1 { bi_op(B::FAdd, o.w, at(a, w, 0), at(a, w, 1))? as u128 } else { lanes(w, n, &|i| pair(i, &|x, y| bi_op(B::FAdd, o.w, x, y).unwrap())) },
        FAbd => each(&|x, y, _| un_op(U::FAbs, o.w, bi_op(B::FSub, o.w, x, y).unwrap())), FEq => each(&|x, y, _| all(f(x, o.w) == f(y, o.w))), FGe => each(&|x, y, _| all(f(x, o.w) >= f(y, o.w))), FGt => each(&|x, y, _| all(f(x, o.w) > f(y, o.w))),
        FGt0 => each(&|x, _, _| all(f(x, o.w) > 0.0)), FGe0 => each(&|x, _, _| all(f(x, o.w) >= 0.0)), FEq0 => each(&|x, _, _| all(f(x, o.w) == 0.0)), FLe0 => each(&|x, _, _| all(f(x, o.w) <= 0.0)), FLt0 => each(&|x, _, _| all(f(x, o.w) < 0.0)),
        FNeg => each(&|x, _, _| un_op(U::FNeg, o.w, x)), FAbs => each(&|x, _, _| un_op(U::FAbs, o.w, x)), FSqrt => each(&|x, _, _| un_op(U::FSqrt, o.w, x)),
        CvtSF => each(&|x, _, _| un_op(U::SF(o.w), o.w, x)), CvtUF => each(&|x, _, _| un_op(U::UF(o.w), o.w, x)), CvtFS => each(&|x, _, _| un_op(U::FS(o.w), o.w, x)), CvtFU => each(&|x, _, _| un_op(U::FU(o.w), o.w, x)),
        CvtL => { if w != 4 { return None } lanes(8, 16, &|i| un_op(U::FF(8), 4, at(a, 4, i + up))) } CvtN => { if w != 4 { return None } narrow(&|i| un_op(U::FF(4), 8, at(a, 8, i))) }
        Tbl(_) | Tbx(_) | DupG | InsG(_) => return None,
    })
}
fn top_bit(v: u64, w: u8) -> bool { v >> (w as u32 * 8 - 1) & 1 != 0 }
pub fn fma(w: u8, a: u64, b: u64, c: u64) -> u64 { if w == 4 { f32::from_bits(a as u32).mul_add(f32::from_bits(b as u32), f32::from_bits(c as u32)).to_bits() as u64 } else { f64::from_bits(a).mul_add(f64::from_bits(b), f64::from_bits(c)).to_bits() } }
