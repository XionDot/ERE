//! Decompiler, middle: makes expressions say what they mean, and removes values nobody needs.
use crate::{dec::{self, D, Dec, End, Tgt, VAL}, ir::*};
use crate::fast::{HashMap, HashSet};

/// Which bits can be anything but zero.
pub fn may(e: &E) -> u64 {
    match e {
        E::K(v) => *v, E::Ld(_, w) => mask(*w), E::Cc(..) | E::Of(..) => 1,
        E::Un(U::Zx, w, a) => may(a) & mask(*w), E::Un(U::Clz | U::Ctz | U::Pop | U::Clo, ..) => 127, E::Un(U::Sx, w, a) => if may(a) & 1 << (*w as u32 * 8 - 1) == 0 { may(a) & mask(*w) } else { u64::MAX }, E::Un(U::SF(w) | U::UF(w) | U::FS(w) | U::FU(w) | U::FX(w) | U::FF(w), ..) => mask(*w), E::Un(_, w, _) => mask(*w),
        E::Bi(o, w, a, b) => { let m = mask(*w); match o {
            B::And => may(a) & may(b) & m, B::Or | B::Xor => (may(a) | may(b)) & m,
            B::Shl => match **b { E::K(k) if k < 64 => (may(a) & m) << k & m, _ => m }, B::Shr => match **b { E::K(k) if k < 64 => (may(a) & m) >> k, _ => { let x = may(a) & m; if x == 0 { 0 } else { u64::MAX >> x.leading_zeros() } } },
            B::Add => { let x = (may(a) & m) | (may(b) & m); if x == 0 { 0 } else { let t = 64 - x.leading_zeros() + 1; if t >= 64 { m } else { ((1 << t) - 1) & m } } }
            o if o.test() => 1, B::DivU | B::RemU => { let x = may(a) & m; if x == 0 { 0 } else { u64::MAX >> x.leading_zeros() } } _ => m } }
        E::Sel(_, a, b) => may(a) | may(b), E::Fma(w, _) | E::Div2(_, _, w, _) => mask(*w), E::R(_) | E::Name(..) => u64::MAX,
    }
}
/// Rewrite `e` knowing that only its bits in `m` matter.
fn trim(e: E, m: u64) -> E {
    if m == u64::MAX { return e }
    match e {
        E::Bi(B::And, w, a, b) => { if let E::K(c) = *b { if c & m == m & mask(w) & (c | !may(&a)) && (!c & m & may(&a)) == 0 { return trim(*a, m) } return bi(B::And, w, trim(*a, m & c), E::K(c)) } bi(B::And, w, trim(*a, m), trim(*b, m)) }
        E::Bi(o @ (B::Or | B::Xor), w, a, b) => { let (a, b) = (trim(*a, m), trim(*b, m)); let cut = |e: E| if m & !mask(w) & may(&e) == 0 { e } else { un(U::Zx, w, e) }; if may(&a) & m == 0 { return cut(b) } if may(&b) & m == 0 { return cut(a) } bi(o, w, a, b) }
        E::Bi(o @ (B::Add | B::Sub | B::Mul), w, a, b) if m != 0 => { let low = u64::MAX >> m.leading_zeros(); let (a, b) = (trim(*a, low), trim(*b, low)); bi(o, w, a, b) }
        E::Bi(B::Shl, w, a, b) => if let E::K(k) = *b && k < 64 { bi(B::Shl, w, trim(*a, m >> k), E::K(k)) } else { E::Bi(B::Shl, w, a, b) },
        E::Bi(B::Shr, w, a, b) => if let E::K(k) = *b && k < 64 { let a = trim(*a, m << k & mask(w)); bi(B::Shr, w, a, E::K(k)) } else { E::Bi(B::Shr, w, a, b) },
        E::Un(U::Zx, w, a) if m & !mask(w) == 0 => trim(*a, m),
        E::Un(U::Sx, w, a) if m & !mask(w) == 0 => trim(*a, m),
        E::K(v) => E::K(if v > m && v & !m == !m & v { v & m } else { v }),
        E::Sel(c, a, b) => sel(*c, trim(*a, m), trim(*b, m)),
        e => e,
    }
}
/// Record which bits of each value `e` uses, when only the bits `m` of `e` itself matter.
fn need(e: &E, m: u64, o: &mut HashMap<Reg, u64>) {
    if m == 0 { return }
    match e {
        E::R(r) => *o.entry(*r).or_default() |= m, E::K(_) | E::Cc(..) => {}
        E::Bi(B::And, _, a, b) => { need(a, if let E::K(c) = **b { m & c } else { m }, o); need(b, m, o) }
        E::Bi(B::Or | B::Xor, w, a, b) => { need(a, m & mask(*w), o); need(b, m & mask(*w), o) }
        E::Bi(B::Add | B::Sub | B::Mul, w, a, b) => { let l = u64::MAX >> (m & mask(*w)).leading_zeros().min(63); let l = if m & mask(*w) == 0 { 0 } else { l }; need(a, l, o); need(b, l, o) }
        E::Bi(B::Shl, w, a, b) if let E::K(k) = **b && k < 64 => need(a, (m & mask(*w)) >> k, o),
        E::Bi(B::Shr, w, a, b) if let E::K(k) = **b && k < 64 => need(a, m << k & mask(*w), o),
        E::Bi(B::Shl | B::Shr | B::Sar | B::Ror, w, a, b) => { need(a, mask(*w), o); need(b, u64::MAX, o) }
        E::Bi(_, w, a, b) => { need(a, mask(*w), o); need(b, mask(*w), o) }
        E::Un(U::Zx, w, a) => need(a, m & mask(*w), o), E::Un(U::Sx, w, a) => need(a, if m & !mask(*w) != 0 { m & mask(*w) | 1 << (*w as u32 * 8 - 1) } else { m }, o), E::Un(_, w, a) => need(a, mask(*w), o),
        E::Sel(c, a, b) => { need(c, u64::MAX, o); need(a, m, o); need(b, m, o) }
        E::Of(_, l) => { need(&l.a, mask(l.w), o); need(&l.b, mask(l.w), o); need(&l.c, u64::MAX, o) }
        E::Fma(w, x) | E::Div2(_, _, w, x) => for q in x.iter() { need(q, mask(*w), o) },
        E::Ld(a, _) => need(a, u64::MAX, o), E::Name(_, v) => for x in v { need(x, u64::MAX, o) },
    }
}
fn pure(e: &E) -> bool { !e.has(&|x| matches!(x, E::Ld(..)) || matches!(x, E::Name(n, _) if n.starts_with("call"))) }
fn and(a: E, b: E) -> E { bi(B::And, 4, a, b) }
fn or(a: E, b: E) -> E { bi(B::Or, 4, a, b) }
/// A condition on the outcome of a known operation, as a comparison.
fn of(c: C, l: &Fl) -> Option<E> {
    let (w, a, b, x) = (l.w, l.a.clone(), l.b.clone(), l.c.clone());
    // Parity of the low byte of a result: used after floating-point comparisons.
    if matches!(c, C::P | C::Np) && matches!(l.op, Fo::Logic | Fo::Sub) { let v = if l.op == Fo::Sub { bi(B::Sub, w, a, b) } else { a }; return Some(bi(if c == C::P { B::Eq } else { B::Ne }, 4, bi(B::And, 4, un(U::Pop, 4, un(U::Zx, 1, v)), k(1)), k(0))) }
    let zero = || k(0);
    let neg = |c: C| of(c.not(), l).map(not);
    Some(match l.op {
        Fo::Sub => match c {
            C::Z => bi(B::Eq, w, a, b), C::B => bi(B::LtU, w, a, b), C::Be => bi(B::LeU, w, a, b), C::L => bi(B::LtS, w, a, b), C::Le => bi(B::LeS, w, a, b),
            C::S => bi(B::LtS, w, bi(B::Sub, w, a, b), zero()), C::O if b == k(0) => zero(), C::O | C::P => return None, C::Cl | C::Cg => return None, _ => return neg(c),
        },
        Fo::CmpS | Fo::CmpU | Fo::FCmpP => { let o = match l.op { Fo::CmpS => B::LtS, Fo::CmpU => B::LtU, _ => B::FLt }; match c { C::Cl => bi(o, w, a, b), C::Cg => bi(o, w, b, a), C::Z => bi(if l.op == Fo::FCmpP { B::FEq } else { B::Eq }, w, a, b), C::P => if l.op == Fo::FCmpP { bi(B::FUno, w, a, b) } else { zero() }, C::Ncl | C::Ncg | C::Nz | C::Np => return neg(c), _ => return None } }
        Fo::Cr => { let bit = |n: u64| bi(B::And, 4, bi(B::Shr, 4, a.clone(), k(n)), k(1)); match c { C::Cl => bit(3), C::Cg => bit(2), C::Z => bit(1), C::P => bit(0), C::Ncl | C::Ncg | C::Nz | C::Np => return neg(c), _ => return None } }
        Fo::Ah => { let on = |m: u64| bi(B::Ne, 4, bi(B::And, 4, a.clone(), k(m)), k(0)); match c { C::S => on(0x80), C::Z => on(0x40), C::P => on(4), C::B => on(1), C::Be => on(0x41), C::O => k(0), C::L => on(0x80), C::Le => on(0xc0), C::Cl | C::Cg | C::Ncl | C::Ncg => return None, _ => return neg(c) } }
        Fo::Bits => { let bit = |n: u64| bi(B::And, 4, bi(B::Shr, 4, a.clone(), k(n)), k(1)); match c { C::S => bit(3), C::Z => bit(2), C::B => bit(1), C::O => bit(0), C::Be => or(bit(1), bit(2)), C::L => bi(B::Ne, 4, bit(3), bit(0)), C::Le => or(bit(2), bi(B::Ne, 4, bit(3), bit(0))), C::P | C::Cl | C::Cg => return None, _ => return neg(c) } }
        Fo::Logic | Fo::LogicA | Fo::LogicC => {
            let (borrow, over) = match l.op { Fo::Logic => (zero(), zero()), Fo::LogicA => (k(1), zero()), _ => (x, b) };
            match c { C::Z => bi(B::Eq, w, a, zero()), C::S => bi(B::LtS, w, a, zero()), C::B => borrow, C::O => over, C::Be => or(borrow, bi(B::Eq, w, a, zero())), C::L => if over == k(0) { bi(B::LtS, w, a, zero()) } else { bi(B::Ne, 4, bi(B::LtS, w, a, zero()), over) }, C::Le => if over == k(0) { bi(B::LeS, w, a, zero()) } else { or(bi(B::Eq, w, a.clone(), zero()), bi(B::Ne, 4, bi(B::LtS, w, a, zero()), over)) }, C::P | C::Cl | C::Cg => return None, _ => return neg(c) }
        }
        Fo::Add | Fo::AddA => {
            if let E::K(v) = b && v & mask(w) != 0 && v & mask(w) != 1 << (w as u32 * 8 - 1) { let c = if l.op == Fo::Add { match c { C::B => C::Ae, C::Ae => C::B, C::Be | C::A => return None, c => c } } else { c }; return of(c, &Fl { op: Fo::Sub, w, a, b: k(v.wrapping_neg() & mask(w)), c: k(0) }) }
            let s = bi(B::Add, w, a.clone(), b);
            match c { C::Z => bi(B::Eq, w, s, zero()), C::S => bi(B::LtS, w, s, zero()), C::B => { let y = bi(B::LtU, w, s, a); if l.op == Fo::Add { y } else { not(y) } } C::Be | C::A if l.op == Fo::Add => return None, C::Be => or(not(bi(B::LtU, w, s.clone(), a)), bi(B::Eq, w, s, zero())), C::L if w < 8 => bi(B::LtS, 8, bi(B::Add, 8, un(U::Sx, w, a), un(U::Sx, w, l.b.clone())), zero()), C::O | C::P | C::L | C::Le | C::Cl | C::Cg => return None, _ => return neg(c) }
        }
        Fo::Adc | Fo::AdcA | Fo::Sbb => {
            let sub = l.op == Fo::Sbb; let o = if sub { B::Sub } else { B::Add };
            match c {
                C::Z => bi(B::Eq, w, bi(o, w, bi(o, w, a, b), x), zero()), C::S => bi(B::LtS, w, bi(o, w, bi(o, w, a, b), x), zero()),
                C::B if w < 8 => { let z = |e| un(U::Zx, w, e); if sub { bi(B::LtU, 8, z(a), bi(B::Add, 8, z(b), x)) } else { let y = bi(B::Shr, 8, bi(B::Add, 8, bi(B::Add, 8, z(a), z(b)), x), k(w as u64 * 8)); if l.op == Fo::Adc { y } else { not(y) } } }
                C::L if w < 8 => { let s = |e| un(U::Sx, w, e); bi(B::LtS, 8, bi(o, 8, bi(o, 8, s(a), s(b)), x), zero()) }
                C::B if sub => sel(x, bi(B::LeU, w, a.clone(), b.clone()), bi(B::LtU, w, a, b)),
                C::B => { let y = sel(x, bi(B::LeU, w, un(U::Not, w, b.clone()), a.clone()), bi(B::LtU, w, un(U::Not, w, b), a)); if l.op == Fo::Adc { y } else { not(y) } }
                C::L if sub => sel(x, bi(B::LeS, w, a.clone(), b.clone()), bi(B::LtS, w, a, b)), C::L if l.op == Fo::AdcA => { let n = un(U::Not, w, b); sel(x, bi(B::LtS, w, a.clone(), n.clone()), bi(B::LeS, w, a, n)) }
                C::Ns | C::Nz | C::Ae | C::Ge => return neg(c), _ => return None,
            }
        }
        Fo::FCmp => match c { C::P => bi(B::FUno, w, a, b), C::Z => or(bi(B::FUno, w, a.clone(), b.clone()), bi(B::FEq, w, a, b)), C::Ae => bi(B::FLe, w, b, a), C::A => bi(B::FLt, w, b, a), C::B | C::Be | C::Np | C::Nz => return neg(c), _ => return None },
        Fo::FCmpA => match c { C::Z => bi(B::FEq, w, a, b), C::S | C::B => bi(B::FLt, w, a, b), C::Be => bi(B::FLe, w, a, b), C::Ge => bi(B::FLe, w, b, a), C::G => bi(B::FLt, w, b, a), C::O => bi(B::FUno, w, a, b), C::P | C::Np | C::Cl | C::Ncl | C::Cg | C::Ncg => return None, _ => return neg(c) },
    })
}
/// Division by a constant is compiled to a multiplication; find the constant again. `m` / 2^`s` over `w` bytes.
fn magic(m: u64, s: u32, w: u8, signed: bool) -> Option<u64> {
    let bits = w as u32 * 8; if s < bits || s > bits + 32 || m == 0 || s >= 127 { return None }
    let p = 1u128 << s; let d = (p + m as u128 - 1) / m as u128;
    if d < 3 || d > mask(w) as u128 { return None }
    // Right for every input when the rounding error is small enough.
    let err = m as u128 * d; if err < p { return None }
    let lim = 1u128 << (s - bits + signed as u32);
    (err - p <= lim).then_some(d as u64)
}
fn strip(e: &E) -> &E { match e { E::Un(U::Zx, _, a) => strip(a), e => e } }
pub fn simp(e: &E) -> E { let mut e = e.clone(); for _ in 0..4 { let n = step(&e); if n == e { break } e = n } e }
/// A number put together from yes-or-no values, each at its own bit.
fn bitset(e: &E, sh: u32, o: &mut Vec<(E, u32)>) -> bool {
    if o.len() > 8 { return false }
    match e {
        E::K(0) => true, e if truth(e) && e.known().is_none() => { o.push((e.clone(), sh)); true }
        E::Un(U::Zx, w, a) => { let n = o.len(); if !bitset(a, sh, o) { return false } let _ = n; o.retain(|x| (x.1 as i64 - sh as i64) < *w as i64 * 8); true }
        E::Bi(B::Shl, _, a, b) => b.known().is_some_and(|k| k < 32 && bitset(a, sh + k as u32, o)),
        E::Bi(B::Shr, _, a, b) => b.known().is_some_and(|k| { let mut v = vec![]; if k > 31 || !bitset(a, 0, &mut v) { return false } for (e, n) in v { if n as u64 >= k { o.push((e, n - k as u32 + sh)) } } true }),
        E::Bi(B::Or, _, a, b) => bitset(a, sh, o) && bitset(b, sh, o),
        E::Bi(B::And, _, a, b) => b.known().is_some_and(|k| { let mut v = vec![]; if !bitset(a, 0, &mut v) { return false } for (e, n) in v { if k >> n & 1 != 0 { o.push((e, n + sh)) } } true }),
        _ => false,
    }
}
fn step(e: &E) -> E {
    if let E::Bi(op @ (B::Eq | B::Ne), _, a, b) = e && let E::K(c) = **b && !truth(a) {
        // The parity of two such values: do they differ?
        if let E::Bi(B::And, _, p, one) = &**a && **one == E::K(1) && let E::Un(U::Pop, _, x) = &**p { let mut v = vec![]; if bitset(x, 0, &mut v) && v.len() <= 2 && v.iter().all(|x| x.1 < 8) { let odd = match &v[..] { [] => k(0), [a] => a.0.clone(), [a, b] => { let un = |e: &E| match e { E::Bi(B::Or, _, a, b) => [a, b].into_iter().find(|x| matches!(***x, E::Bi(B::FUno, ..))).is_some(), _ => false }; if let E::Bi(B::Or, _, x, y) = &a.0 && un(&a.0) && matches!(b.0, E::Bi(B::FUno, ..)) { if matches!(**x, E::Bi(B::FUno, ..)) { (**y).clone() } else { (**x).clone() } } else if let E::Bi(B::Or, _, x, y) = &b.0 && un(&b.0) && matches!(a.0, E::Bi(B::FUno, ..)) { if matches!(**x, E::Bi(B::FUno, ..)) { (**y).clone() } else { (**x).clone() } } else { bi(B::Ne, 4, a.0.clone(), b.0.clone()) } } _ => unreachable!() }; return if (*op == B::Eq) == (c == 0) { not(odd) } else { odd } } }
        let mut v = vec![];
        if matches!(**a, E::Bi(B::And | B::Or | B::Shr | B::Shl, ..) | E::Un(U::Zx, ..)) && bitset(a, 0, &mut v) && !v.is_empty() && v.iter().any(|x| matches!(x.0, E::Bi(o, ..) if o.float() || o == B::Or)) {
            let all = v.iter().fold(0u64, |n, x| n | 1 << x.1); if c & !all != 0 { return k((*op == B::Ne) as u64) }
            let e = if c == 0 { not(v.iter().map(|x| x.0.clone()).reduce(or).unwrap()) } else { v.iter().map(|x| if c >> x.1 & 1 != 0 { x.0.clone() } else { not(x.0.clone()) }).reduce(and).unwrap() };
            return if *op == B::Eq { e } else { not(e) };
        }
    }
    // Less, equal or not comparable: the opposite of more.
    if let E::Bi(op @ (B::Or | B::And), _, a, b) = e && truth(a) && truth(b) {
        let mut v = vec![]; fn flat(e: &E, op: B, o: &mut Vec<E>) { match e { E::Bi(p, _, a, b) if *p == op => { flat(a, op, o); flat(b, op, o) } e => if !o.contains(e) { o.push(e.clone()) } } } flat(e, *op, &mut v);
        if *op == B::Or && let Some(E::Bi(_, w, x, y)) = v.iter().find(|e| matches!(e, E::Bi(B::FUno, ..))).cloned() {
            let has = |o: B, p: &E, q: &E| v.iter().any(|e| matches!(e, E::Bi(z, _, a, b) if *z == o && **a == *p && **b == *q));
            for (x, y) in [(&*x, &*y), (&*y, &*x)] { let (lt, eq) = (has(B::FLt, x, y), has(B::FEq, x, y) || has(B::FEq, y, x)); if lt || has(B::FLe, x, y) {
                let new = not(if eq || has(B::FLe, x, y) { bi(B::FLt, w, y.clone(), x.clone()) } else { bi(B::FLe, w, y.clone(), x.clone()) });
                let same = |a: &E, b: &E| a == x && b == y || a == y && b == x;
                let rest: Vec<E> = v.iter().filter(|e| !matches!(e, E::Bi(z, _, a, b) if matches!(z, B::FUno | B::FLt | B::FLe | B::FEq) && same(a, b) && (*z != B::FLt || **a == *x) && (*z != B::FLe || **a == *x))).cloned().collect();
                return rest.into_iter().fold(new, or);
            } }
        }
    }
    if let E::Bi(B::Ror, w, a, b) = e && let E::K(n) = **b && n >= *w as u64 * 8 { return bi(B::Ror, *w, (**a).clone(), E::K(n % (*w as u64 * 8))) }
    if let E::Bi(B::Ror, 4, a, b) = e && **b == E::K(16) && let E::Bi(B::Or, 4, x, y) = &**a { for (x, y) in [(x, y), (y, x)] { if let (E::Bi(B::And, 4, p, m), E::Bi(B::And, 4, q, n)) = (&**x, &**y) && **m == E::K(0xff00ff) && **n == E::K(0xff00ff00) && let (E::Bi(B::Shr, 4, p, i), E::Bi(B::Shl, 4, q, j)) = (&**p, &**q) && **i == E::K(8) && **j == E::K(8) && strip(p) == strip(q) { return un(U::Bswap, 4, (**p).clone()) } } }
    // The two halves of one value, put together again.
    if let E::Bi(B::Or, 8, a, b) = e { for (lo, hi) in [(a, b), (b, a)] { if let E::Bi(B::Shl, 8, h, n) = &**hi && **n == E::K(32) { let mut h = &**h; while let E::Un(U::Zx, 4 | 8, x) = h { h = x } if let (E::Un(U::Zx, 4, l), E::Bi(B::Shr, 8, x, n)) = (&**lo, h) && **n == E::K(32) && x == l { return (**l).clone() } if let (E::K(l), E::K(h)) = (&**lo, h) { return E::K(l & 0xffff_ffff | h << 32) } if let E::Bi(B::Sar, 4, x, n) = h && **n == E::K(31) && strip(x) == strip(lo) && may(lo) <= 0xffff_ffff { return un(U::Sx, 4, (**x).clone()) } } } }
    if let E::Bi(B::LtU, _, a, b) = e && **a == E::K(0) && truth(b) { return (**b).clone() }
    if let E::Bi(B::LeU, _, a, b) = e && **b == E::K(0) && truth(a) { return not((**a).clone()) }
    if let E::Bi(B::Eq, _, a, b) = e && **b == E::K(1) && truth(a) { return (**a).clone() }
    if let E::Bi(B::Or, w, a, b) = e && let E::K(k) = **b && k & mask(*w) == mask(*w) && pure(a) { return E::K(mask(*w)) }
    // A choice between constants, compared with a constant.
    if let E::Bi(o, w, a, b) = e && o.test() && !o.float() && let (E::Sel(c, x, y), E::K(_)) = (&**a, &**b) && matches!(**x, E::K(_)) && matches!(**y, E::K(_) | E::Sel(..)) { return E::Sel(c.clone(), Box::new(simp(&bi(*o, *w, (**x).clone(), (**b).clone()))), Box::new(simp(&bi(*o, *w, (**y).clone(), (**b).clone())))) }
    if let E::Sel(c, x, y) = e && truth(c) && (**x == E::K(1) && **y == E::K(0)) { return (**c).clone() }
    if let E::Sel(c, x, y) = e && truth(c) && (**x == E::K(0) && **y == E::K(1)) { return not((**c).clone()) }
    if let E::Sel(_, x, y) = e && x == y && pure(e) { return (**x).clone() }
    let g = |e: &E| step(e);
    match e {
        E::K(_) | E::R(_) | E::Cc(..) => e.clone(),
        E::Ld(a, w) => ld(g(a), *w),
        E::Name(n, v) => E::Name(n.clone(), v.iter().map(g).collect()),
        E::Of(c, l) => { let l = Fl { op: l.op, w: l.w, a: trim(g(&l.a), mask(l.w)), b: trim(g(&l.b), mask(l.w)), c: g(&l.c) }; let l = if let E::K(v) = l.b { Fl { b: k(v & mask(l.w)), ..l } } else { l }; if let (E::K(a), E::K(b), E::K(x)) = (&l.a, &l.b, &l.c) && let Some(v) = bits(l.op, l.w, *a, *b, *x).is(*c) { return k(v as u64) } of(*c, &l).map_or_else(|| E::Of(*c, Box::new(l)), |x| step(&x)) }
        E::Fma(w, x) => E::Fma(*w, Box::new([g(&x[0]), g(&x[1]), g(&x[2])])),
        E::Div2(s, rem, w, x) => {
            let (h, l, d) = (trim(g(&x[0]), mask(*w)), trim(g(&x[1]), mask(*w)), trim(g(&x[2]), mask(*w)));
            let top = *w as u64 * 8 - 1;
            let plain = if *s { matches!(&h, E::Bi(B::Sar, n, a, b) if n == w && **a == l && **b == E::K(top)) || matches!((&h, &l), (E::K(0), l) if may(l) >> top & 1 == 0) } else { h == k(0) || may(&h) & mask(*w) == 0 };
            if plain { bi(match (s, rem) { (true, false) => B::DivS, (true, true) => B::RemS, (false, false) => B::DivU, _ => B::RemU }, *w, l, d) } else { E::Div2(*s, *rem, *w, Box::new([h, l, d])) }
        }
        E::Sel(c, a, b) => {
            let (c, a, b) = (g(c), g(a), g(b));
            if let (E::K(1), E::K(0)) = (&a, &b) && truth(&c) { return c }
            if let (E::K(0), E::K(1)) = (&a, &b) && truth(&c) { return not(c) }
            if let E::Bi(B::Eq, 8, x, z) = &c && **z == k(0) && truth(x) { return sel((**x).clone(), b, a) }
            sel(c, a, b)
        }
        E::Un(o, w, a) => {
            let a = g(a);
            match o {
                U::Zx => { if may(&a) & !mask(*w) == 0 { return a } let t = trim(a, mask(*w)); un(U::Zx, *w, t) }
                U::Sx => { let t = trim(a, mask(*w)); if may(&t) & !(mask(*w) >> 1) == 0 { return t } un(U::Sx, *w, t) }
                U::Neg | U::Not | U::Bswap | U::Clz | U::Ctz | U::Pop | U::Rbit => { let t = trim(a, mask(*w));
                    // -(x < 0 ...) of a truth is a mask; leave it. not of a truth xor 1 is handled below.
                    un(*o, *w, t) }
                U::FF(8) if *w == 4 => un(*o, *w, a), U::FF(4) => { if let E::Un(U::FF(8), 4, i) = &a { return un(U::Zx, 4, (**i).clone()) } un(*o, *w, a) }
                _ => un(*o, *w, if matches!(o, U::SF(_) | U::UF(_)) { trim(a, mask(*w)) } else { trim(a, mask(*w)) }),
            }
        }
        E::Bi(o, w, a, b) => {
            let (a, b) = (g(a), g(b)); let m = mask(*w); let w = *w;
            let (a, b) = if matches!(o, B::Shl | B::Shr | B::Sar | B::Ror) { (trim(a, m), trim(b, 0xff)) } else { (trim(a, m), trim(b, m)) };
            let bitsn = w as u64 * 8;
            match (o, &a, &b) {
                (B::And, x, E::K(c)) if may(x) & m & !c == 0 => return un(U::Zx, w, a.clone()),
                (B::And, E::Bi(o2 @ (B::Or | B::Xor), n, x, y), E::K(c)) if *n >= w => { if may(x) & c == 0 { return bi(B::And, w, (**y).clone(), b.clone()) } if may(y) & c == 0 { return bi(B::And, w, (**x).clone(), b.clone()) } let _ = o2; }
                // (x << n) >> n: keeping or sign-extending the low part.
                (B::Shr, E::Bi(B::Shl, n, x, s), E::K(c)) if *n == w && **s == b && *c < bitsn => return bi(B::And, w, (**x).clone(), k(m >> c)),
                (B::Sar, E::Bi(B::Shl, n, x, s), E::K(c)) if *n == w && **s == b && matches!(bitsn - c, 8 | 16 | 32) => return un(U::Zx, w, un(U::Sx, ((bitsn - c) / 8) as u8, (**x).clone())),
                (B::Sar, x, E::K(_)) if may(x) >> (bitsn - 1) & 1 == 0 => return bi(B::Shr, w, a, b),
                // Only the low byte was set; what sat above it was never meant to be read.
                (B::And, x, E::K(c)) if crate::dec::is_undef(x) && c & 0xff == 0 && (c | 0xffff) & mask(w) == mask(w) => return k(0),
                (B::Shr, E::Bi(B::And, _, x, y), E::K(c)) if let E::K(q) = **y && *c < 64 => { let q2 = q >> c; if q2 == 0 { return k(0) } return bi(B::And, w, bi(B::Shr, w, (**x).clone(), b.clone()), k(q2)) }
                (B::Shr, x, E::K(c)) if *c < bitsn && *c > 0 && w < 8 && x.fits(w) => {}
                // Comparisons of truths.
                (B::Eq, x, E::K(0)) | (B::Ne, x, E::K(1)) if truth(x) && matches!(x, E::Bi(..) | E::Of(..)) && !matches!(x, E::Bi(B::FEq | B::FLt | B::FLe | B::FUno, ..)) && !matches!(x, E::Bi(B::And | B::Or, _, p, q) if p.has(&|e| matches!(e, E::Bi(z, ..) if z.float())) || q.has(&|e| matches!(e, E::Bi(z, ..) if z.float()))) => return not(a.clone()),
                (B::Ne, x, E::K(0)) | (B::Eq, x, E::K(1)) if truth(x) => return a,
                (B::Xor, x, E::K(1)) if truth(x) => return not(a.clone()),
                (B::Eq | B::Ne, E::Bi(B::Sub | B::Xor, n, x, y), E::K(0)) if *n == w => return bi(*o, w, (**x).clone(), (**y).clone()),
                (B::Eq | B::Ne, E::Un(U::Neg | U::Bswap, n, x), E::K(0)) if *n == w => return bi(*o, w, (**x).clone(), k(0)),
                (B::Eq | B::Ne | B::LtU | B::LeU, x, E::K(c)) if w > 1 && let E::Un(U::Zx, n, _) | E::Ld(_, n) = x && *n < w && *c <= mask(*n) => return E::Bi(*o, *n, Box::new(a.clone()), Box::new(b.clone())),
                // Unsigned: x < 1 is x == 0, 0 < x is x != 0.
                (B::LtU, x, E::K(1)) => return bi(B::Eq, w, x.clone(), k(0)), (B::LeU, x, E::K(0)) => return bi(B::Eq, w, x.clone(), k(0)), (B::LtU, E::K(0), x) => return bi(B::Ne, w, x.clone(), k(0)), (B::LeU, E::K(1), x) => return bi(B::Ne, w, x.clone(), k(0)),
                (B::LtS, x, E::K(1)) => return bi(B::LeS, w, x.clone(), k(0)), (B::LeS, E::K(1), x) => return bi(B::LtS, w, k(0), x.clone()),
                // A sum of the same thing.
                (B::Add, x, y) if x == y && !matches!(x, E::K(_)) && pure(x) => return bi(B::Mul, w, x.clone(), k(2)),
                (B::Add, E::Bi(B::Mul, n, x, c), y) if *n == w && **x == *y && pure(y) && let E::K(c) = **c => return bi(B::Mul, w, y.clone(), k((c + 1) & m)),
                (B::Add, y, E::Bi(B::Mul, n, x, c)) if *n == w && **x == *y && pure(y) && let E::K(c) = **c => return bi(B::Mul, w, y.clone(), k(c.wrapping_add(1) & m)),
                (B::Add, y, E::Bi(B::Shl, n, x, c)) | (B::Add, E::Bi(B::Shl, n, x, c), y) if *n == w && **x == *y && pure(y) && let E::K(c) = **c && c < 8 => return bi(B::Mul, w, y.clone(), k((1 << c) + 1)),
                (B::Sub, E::Bi(B::Shl, n, x, c), y) if *n == w && **x == *y && pure(y) && let E::K(c) = **c && c < 32 => return bi(B::Mul, w, y.clone(), k((1u64 << c) - 1)),
                (B::Mul, E::Bi(B::Mul, n, x, c), E::K(d)) if *n == w && let E::K(c) = **c => return bi(B::Mul, w, (**x).clone(), k(c.wrapping_mul(*d) & m)),
                (B::Shl, E::Bi(B::Mul, n, x, c), E::K(d)) if *n == w && *d < 32 && let E::K(c) = **c => return bi(B::Mul, w, (**x).clone(), k((c << d) & m)),
                (B::Add, x, E::Un(U::Neg, n, y)) if *n == w => return bi(B::Sub, w, x.clone(), (**y).clone()), (B::Add, E::Un(U::Neg, n, y), x) if *n == w => return bi(B::Sub, w, x.clone(), (**y).clone()), (B::Sub, x, E::Un(U::Neg, n, y)) if *n == w => return bi(B::Add, w, x.clone(), (**y).clone()),
                // Constants to the outside of a sum.
                (B::Add, E::Bi(B::Add, n, x, c), y) if *n == w && matches!(**c, E::K(_)) && !matches!(y, E::K(_)) => return bi(B::Add, w, bi(B::Add, w, (**x).clone(), y.clone()), (**c).clone()),
                (B::Add, y, E::Bi(B::Add, n, x, c)) if *n == w && matches!(**c, E::K(_)) => return bi(B::Add, w, bi(B::Add, w, y.clone(), (**x).clone()), (**c).clone()),
                (B::Sub, E::Bi(B::Add, n, x, c), y) if *n == w && matches!(**c, E::K(_)) => return bi(B::Add, w, bi(B::Sub, w, (**x).clone(), y.clone()), (**c).clone()),
                // x - (x / d) * d
                (B::Sub, x, E::Bi(B::Mul, n, q, d)) if *n == w && let E::Bi(dv @ (B::DivU | B::DivS), z, y, d2) = strip(q) && *z == w && **y == *x && d2 == d && pure(x) => return bi(if *dv == B::DivU { B::RemU } else { B::RemS }, w, x.clone(), (**d).clone()),
                (B::Sub, x, E::Bi(B::Shl, n, q, s)) if *n == w && let E::K(s) = **s && s < 32 && let E::Bi(dv @ (B::DivU | B::DivS), z, y, d2) = strip(q) && *z == w && **y == *x && **d2 == k(1 << s) && pure(x) => return bi(if *dv == B::DivU { B::RemU } else { B::RemS }, w, x.clone(), k(1 << s)),
                // Multiply and keep the top: division by a constant.
                (B::Shr, E::Bi(B::Mul, 8, x, c), E::K(s)) if w == 8 && let E::K(c) = **c && may(x) <= u32::MAX as u64 && let Some(d) = magic(c, *s as u32, 4, false) => return bi(B::DivU, 4, (**x).clone(), k(d)),
                (B::Shr, E::Bi(B::MulHU, n, x, c), E::K(s)) if *n == w && let E::K(c) = **c && let Some(d) = magic(c, *s as u32 + bitsn as u32, w, false) => return bi(B::DivU, w, (**x).clone(), k(d)),
                (B::MulHU, x, E::K(c)) if let Some(d) = magic(*c, bitsn as u32, w, false) => return bi(B::DivU, w, x.clone(), k(d)),
                // The signed form subtracts the sign.
                (B::Sub, E::Bi(B::Sar | B::Shr, n, hi, s), E::Bi(B::Sar, n2, x, t)) if *n == w && *n2 == w && **t == k(bitsn - 1) && let E::K(s) = **s && let Some((y, c)) = high(hi, w) && y == **x && let Some(d) = magic(c, s as u32 + bitsn as u32, w, true) => return bi(B::DivS, w, y, k(d)),
                (B::Add, E::Bi(B::Sar, n, hi, s), E::Bi(B::Shr, n2, q, t)) if *n == w && *n2 == w && **t == k(bitsn - 1) && (**q == **hi || **q == a) && let E::K(s) = **s && let Some((y, c)) = high(hi, w) && let Some(d) = magic(c, s as u32 + bitsn as u32, w, true) => return bi(B::DivS, w, y, k(d)),
                (B::Add, E::Bi(B::MulHS, n, x, c), E::Bi(B::Shr, n2, q, t)) if *n == w && *n2 == w && **t == k(bitsn - 1) && **q == a && let E::K(c) = **c && let Some(d) = magic(c, bitsn as u32, w, true) => return bi(B::DivS, w, (**x).clone(), k(d)),
                // Signed division by a power of two: add d - 1 to negative numbers, then shift.
                (B::Sar, E::Bi(B::Add, n, p, q), E::K(s)) if *n == w && *s > 0 && *s < bitsn - 1 => { for (x, y) in [(p, q), (q, p)] { if bias(y, x, w, *s) { return bi(B::DivS, w, (**x).clone(), k(1 << s)) } } }
                (B::Sar, E::Sel(c, p, q), E::K(s)) if *s > 0 && *s < bitsn - 1 => { let (x, y) = if matches!(&**c, E::Bi(B::LtS, n, z, t) if *n == w && **t == k(0) && *z == *q) { (q, p) } else { (p, q) }; if matches!(&**c, E::Bi(B::LtS, n, z, t) if *n == w && **t == k(0) && z == x) && **y == bi(B::Add, w, (**x).clone(), k((1 << s) - 1)) { return bi(B::DivS, w, (**x).clone(), k(1 << s)) } }
                // Two comparisons that make a float inequality.
                (B::Or, x, y) if truth(x) && truth(y) => {
                    for (p, q) in [(x, y), (y, x)] {
                        if let E::Bi(B::FUno, n, a1, b1) = p {
                            if let E::Bi(B::Eq, 8, i, z) = q && **z == k(0) && let E::Bi(B::Or, _, u, e) = &**i && **u == *p && matches!(&**e, E::Bi(B::FEq, m2, a2, b2) if m2 == n && a2 == a1 && b2 == b1) { return E::Bi(B::Eq, 8, e.clone(), Box::new(k(0))) }
                            if let E::Bi(B::Eq, 8, i, z) = q && **z == k(0) && matches!(&**i, E::Bi(B::FEq, m2, a2, b2) if m2 == n && a2 == a1 && b2 == b1) { return q.clone() }
                        }
                    }
                }
                _ => {}
            }
            bi(*o, w, a, b)
        }
    }
}
/// The high half of x * c, however it is written; `c` adjusted for the forms that add x back.
fn high(e: &E, w: u8) -> Option<(E, u64)> {
    let bits = w as u64 * 8;
    match strip(e) {
        E::Bi(B::MulHS, n, x, c) if *n == w => c.known().map(|c| ((**x).clone(), c & mask(w))).filter(|x| x.1 >> (bits - 1) == 0),
        // With a constant past the signed range the product comes out x too small.
        E::Bi(B::Add, n, p, q) if *n == w => { for (p, q) in [(p, q), (q, p)] { if let E::Bi(B::MulHS, n2, x, c) = strip(p) && *n2 == w && **x == **q && let E::K(c) = **c && c >> (bits - 1) & 1 != 0 { return Some(((**x).clone(), c & mask(w))) } } None }
        E::Bi(B::Shr | B::Sar, 8, m, s) if w == 4 && **s == E::K(32) => if let E::Bi(B::Mul, 8, x, c) = &**m && let E::Un(U::Sx, 4, x) = &**x && let E::K(c) = **c && (c as i64) == sx(c, 4) && c >> 31 == 0 { Some(((**x).clone(), c)) } else { None },
        _ => None,
    }
}
/// Is `y` what must be added to `x` so that shifting right by `s` rounds toward zero?
fn bias(y: &E, x: &E, w: u8, s: u64) -> bool {
    let bits = w as u64 * 8;
    match strip(y) {
        E::Bi(B::Shr, n, a, b) if *n == w && **b == E::K(bits - s) => matches!(strip(a), E::Bi(B::Sar, n, a, b) if *n == w && **a == *x && matches!(**b, E::K(k) if k >= s - 1 && k == bits - 1 || k == s - 1)) || s == 1 && *strip(a) == *strip(x),
        E::Bi(B::And, _, a, b) if **b == E::K((1 << s) - 1) => matches!(strip(a), E::Bi(B::Sar, n, a, b) if *n == w && **a == *x && **b == E::K(bits - 1)),
        E::Bi(B::LtS, n, a, b) if s == 1 => *n == w && **a == *x && **b == E::K(0),
        _ => false,
    }
}

fn effects(d: &D) -> bool { !matches!(d, D::Let(..)) }
/// Repeat until nothing changes: simplify, forget copies, drop the unused, and write single uses in place.
/// Machines that insist on aligned memory touch wide values a byte at a time. Put those back together.
fn wide(d: &mut Dec) {
    let z = d.ptr(); let be = d.e.be;
    let mut def: HashMap<Reg, (usize, usize, E)> = HashMap::default();
    for (i, b) in d.b.iter().enumerate() { for (j, x) in b.d.iter().enumerate() { if let D::Let(v, e) = x { def.insert(*v, (i, j, e.clone())); } } }
    fn place(e: &E, z: u8, def: &HashMap<Reg, (usize, usize, E)>, deep: u8) -> (E, i64) { match e { E::K(k) => (E::K(0), sx(*k, z)), E::Bi(B::Add, w, a, b) if *w == z && let E::K(k) = **b => { let (r, o) = place(a, z, def, deep); (r, o + sx(k, z)) } E::R(v) if deep < 6 => match def.get(v) { Some((_, _, n @ E::Bi(B::Add, w, _, b))) if *w == z && matches!(**b, E::K(_)) => place(n, z, def, deep + 1), Some((_, _, n @ E::R(_))) => place(n, z, def, deep + 1), _ => (e.clone(), 0) }, _ => (e.clone(), 0) } }
    // Loads: which byte of which place ends up at which position of the value.
    #[allow(clippy::type_complexity)]
    fn leaves(e: &E, sh: u32, w: u8, def: &HashMap<Reg, (usize, usize, E)>, o: &mut Vec<(Reg, usize, usize, E, u8, u32)>, deep: u8) -> bool {
        if deep > 40 || o.len() > 8 { return false }
        match e {
            E::Bi(B::Or | B::Add | B::Xor, n, a, b) if *n >= 2 && !matches!(**b, E::K(_)) => leaves(a, sh, w.min(*n), def, o, deep + 1) && leaves(b, sh, w.min(*n), def, o, deep + 1),
            E::Bi(B::Shl, n, a, b) => match **b { E::K(k) if k % 8 == 0 && k < 64 => leaves(a, sh + k as u32, w.min(*n), def, o, deep + 1), _ => false },
            E::Un(U::Zx, _, a) => leaves(a, sh, w, def, o, deep + 1),
            E::R(v) => match def.get(v) { Some((i, j, E::Ld(a, n))) if *n <= 4 => { o.push((*v, *i, *j, (**a).clone(), *n, sh)); true } Some((_, _, e)) if matches!(e, E::Bi(B::Or | B::Add | B::Xor | B::Shl, ..) | E::Un(U::Zx, ..) | E::R(_)) => leaves(e, sh, w, def, o, deep + 1), _ => false },
            _ => false,
        }
    }
    let mut add: Vec<(usize, usize, Reg, E)> = vec![]; let mut put: HashMap<Reg, E> = HashMap::default(); let mut known: HashMap<(Reg, u8), Reg> = HashMap::default();
    for i in 0..d.b.len() { for j in 0..d.b[i].d.len() {
        let D::Let(v, e @ E::Bi(B::Or | B::Add | B::Xor, w, ..)) = &d.b[i].d[j] else { continue };
        let mut o = vec![]; if !leaves(e, 0, *w, &def, &mut o, 0) || o.len() < 2 { continue }
        o.sort_by_key(|x| x.5);
        let (first, total) = (o[0].5, o.iter().map(|x| x.4 as u32).sum::<u32>());
        if !matches!(total, 2 | 4 | 8) || first + total * 8 > *w as u32 * 8 || o.iter().any(|x| x.1 != o[0].1) { continue }
        let mut at = first; if !o.iter().all(|x| { let k = x.5 == at; at += x.4 as u32 * 8; k }) { continue }
        let p: Vec<(E, i64)> = o.iter().map(|x| place(&x.3, z, &def, 0)).collect();
        let low = p.iter().map(|x| x.1).min().unwrap(); let mut run = 0i64;
        if !p.iter().zip(&o).all(|(x, l)| { let want = if be { total as i64 - run - l.4 as i64 } else { run }; run += l.4 as i64; x.0 == p[0].0 && x.1 - low == want }) { continue }
        let (a, b) = (o.iter().map(|x| x.2).min().unwrap(), o.iter().map(|x| x.2).max().unwrap()); let k = o[0].1;
        if d.b[k].d[a..b].iter().any(effects) { continue }
        let first_reg = o.iter().find(|x| x.2 == b).unwrap().0;
        let n = *known.entry((first_reg, total as u8)).or_insert_with(|| { let n = d.next; d.next += 1; add.push((k, b, n, E::Ld(Box::new(simp(&bi(B::Add, z, p[0].0.clone(), E::K(low as u64 & if z == 4 { 0xffff_ffff } else { u64::MAX })))), total as u8))); n });
        let val = if first > 0 { bi(B::Shl, *w, E::R(n), E::K(first as u64)) } else { E::R(n) };
        put.insert(*v, val);
    } }
    if !put.is_empty() {
        for b in &mut d.b { for x in &mut b.d { if let D::Let(v, e) = x && let Some(n) = put.get(v) { *e = n.clone() } } }
        add.sort_by_key(|x| std::cmp::Reverse((x.0, x.1)));
        for (i, j, v, e) in add { d.b[i].d.insert(j + 1, D::Let(v, e)) }
        def.clear(); for (i, b) in d.b.iter().enumerate() { for (j, x) in b.d.iter().enumerate() { if let D::Let(v, e) = x { def.insert(*v, (i, j, e.clone())); } } }
    }
    // Stores: pieces of one value going to neighbouring bytes.
    fn piece(e: &E, w: u8, def: &HashMap<Reg, (usize, usize, E)>, deep: u8) -> (E, u32) {
        match e {
            E::Un(U::Zx, n, a) if *n >= w => piece(a, w, def, deep), E::Bi(B::Shr | B::Sar, n, a, b) if let E::K(k) = **b && k % 8 == 0 && k as u32 + w as u32 * 8 <= *n as u32 * 8 => { let (r, o) = piece(a, *n, def, deep); if o > 0 || matches!(r, E::R(_)) { (r, o + k as u32) } else { (e.clone(), 0) } }
            E::Bi(B::And, _, a, b) if let E::K(k) = **b && k & (if w >= 8 { u64::MAX } else { (1 << (w * 8)) - 1 }) == (if w >= 8 { u64::MAX } else { (1 << (w * 8)) - 1 }) => piece(a, w, def, deep),
            E::R(v) if deep < 8 => match def.get(v) { Some((_, _, n)) if matches!(n, E::Bi(B::Shr | B::Sar | B::And, ..) | E::Un(U::Zx, ..) | E::R(_)) => { let (r, o) = piece(n, w, def, deep + 1); if matches!(r, E::R(_)) { (r, o) } else { (e.clone(), 0) } } _ => (e.clone(), 0) },
            _ => (e.clone(), 0),
        }
    }
    for b in &mut d.b {
        let mut i = 0;
        'n: while i < b.d.len() {
            let D::St(a, v, w) = &b.d[i] else { i += 1; continue }; if *w > 4 { i += 1; continue }
            let (base, off) = place(a, z, &def, 0); let (val, bit) = piece(v, *w, &def, 0);
            if !matches!(val, E::R(_)) { i += 1; continue }
            // Everything stored from here on without a read, a call or a store elsewhere in between.
            let mut set: Vec<(usize, i64, u8, E, u32)> = vec![(i, off, *w, val.clone(), bit)];
            for j in i + 1..b.d.len() { match &b.d[j] {
                D::St(a, v, w) => { let (r, o) = place(a, z, &def, 0); if r != base { break } if set.iter().any(|x| o < x.1 + x.2 as i64 && x.1 < o + *w as i64) { break } let (v, k) = piece(v, *w, &def, 0); set.push((j, o, *w, v, k)) }
                D::Let(_, e) if !e.has(&|x| matches!(x, E::Ld(..)) || matches!(x, E::Name(..))) => {} _ => break } }
            for total in [8i64, 4, 2] {
                if total <= *w as i64 { continue }
                let mut part: Vec<&(usize, i64, u8, E, u32)> = set.iter().filter(|x| x.3 == val).collect(); part.sort_by_key(|x| x.1);
                let lows: Vec<i64> = part.iter().map(|x| x.1).filter(|l| *l <= off && off < l + total).collect();
                for low in lows {
                    let g: Vec<_> = part.iter().filter(|x| x.1 >= low && x.1 + x.2 as i64 <= low + total).collect();
                    if g.iter().map(|x| x.2 as i64).sum::<i64>() != total { continue }
                    let shift = g.iter().map(|x| x.4).min().unwrap(); let mut at = low;
                    if !g.iter().all(|x| { let ok = x.1 == at && (x.4 - shift) as i64 == 8 * if be { total - (x.1 - low) - x.2 as i64 } else { x.1 - low }; at += x.2 as i64; ok }) { continue }
                    let vw = if shift as i64 + total * 8 > 32 { 8 } else { 4 };
                    let v = if shift > 0 { bi(B::Shr, vw, val.clone(), E::K(shift as u64)) } else { val.clone() };
                    let addr = simp(&bi(B::Add, z, base.clone(), E::K(low as u64 & if z == 4 { 0xffff_ffff } else { u64::MAX })));
                    let last = g.iter().map(|x| x.0).max().unwrap(); let gone: HashSet<usize> = g.iter().map(|x| x.0).collect();
                    b.d[last] = D::St(addr, v, total as u8);
                    let mut n = 0; b.d.retain(|_| { let k = n == last || !gone.contains(&n); n += 1; k });
                    continue 'n;
                }
            }
            i += 1;
        }
    }
}

pub fn run(d: &mut Dec) {
    wide(d);
    let z = d.ptr();
    // The secret that guards the stack reads as zero: the check around it is the compiler's, not the program's.
    let guard: HashSet<u64> = d.e.fixups().iter().filter_map(|(a, f)| match f { crate::elf::Fix::Import { name, .. } if name == "__stack_chk_guard" => Some(*a), _ => None }).collect();
    for round in 0..30 {
        let mut any = false;
        // Constants kept in read-only memory.
        if round < 12 {
            let e = d.e;
            let rd = |d: &Dec, x: &E| if let E::Ld(a, w) = x { match &**a { E::Ld(p, _) if p.known().is_some_and(|p| guard.contains(&p)) => Some(E::K(0)), E::K(a) if e.under(*a).is_some_and(|n| n.ends_with("stack_chk_guard")) => Some(E::K(0)), E::K(a) if *w == z && let Ok(i) = e.fixups().binary_search_by_key(a, |x| x.0) && let crate::elf::Fix::Import { name, weak: false, add: 0 } = &e.fixups()[i].1 && !name.starts_with("__stack_chk") => Some(E::Name(format!("addr:{name}"), vec![])), E::K(a) if e.read_only(*a) || *w == z && e.in_got(*a) => d.read(*a, *w).map(E::K), E::Sel(c, x, y) if let (E::K(x), E::K(y)) = (&**x, &**y) && e.read_only(*x) && e.read_only(*y) => Some(E::Sel(c.clone(), Box::new(E::K(d.read(*x, *w)?)), Box::new(E::K(d.read(*y, *w)?)))), _ => None } } else { None };
            let mut b = std::mem::take(&mut d.b);
            for b in &mut b { for x in &mut b.d { dec::each_d(x, &mut |e| if e.has(&|q| matches!(q, E::Ld(a, _) if matches!(**a, E::K(_) | E::Ld(..) | E::Bi(..) | E::Sel(..)))) { let n = dec::subst(&simp(e), &mut |q| rd(d, q)); if n != *e { *e = n; any = true } }) } dec::each_end(&mut b.end, &mut |e| if e.has(&|q| matches!(q, E::Ld(..))) { let n = dec::subst(&simp(e), &mut |q| rd(d, q)); if n != *e { *e = n; any = true } }) }
            d.b = b;
        }
        // Copies and constants, and phis that choose between one thing.
        let mut same: HashMap<Reg, E> = HashMap::default();
        for b in &mut d.b {
            b.d.retain_mut(|x| {
                dec::each_d(x, &mut |e| { let n = simp(e); if n != *e { *e = n; any = true } });
                if let D::Let(v, e) = x && (matches!(e, E::K(_) | E::R(_)) || dec::is_undef(e) || z == 4 && matches!(e, E::Bi(B::Shr, 8, a, b) if matches!(**a, E::R(_)) && **b == E::K(32)) || z == 4 && matches!(e, E::Un(U::Zx, 4, a) if matches!(**a, E::R(_))) || matches!(e, E::Bi(B::Add, _, a, b) if **a == E::R(dec::SP0) && matches!(**b, E::K(_)))) { same.insert(*v, e.clone()); any = true; return false }
                true
            });
            dec::each_end(&mut b.end, &mut |e| { let n = simp(e); if n != *e { *e = n; any = true } });
            b.phi.retain_mut(|(v, a)| {
                for x in a.iter_mut() { let n = simp(&x.1); if n != x.1 { x.1 = n } }
                let mut one: Option<&E> = None; let mut many = false;
                for (_, e) in a.iter() { if *e == E::R(*v) { continue } match one { None => one = Some(e), Some(o) if o == e || dec::is_undef(o) && dec::is_undef(e) => {} _ => many = true } }
                if !many && let Some(o) = one && (matches!(o, E::K(_) | E::R(_)) || dec::is_undef(o) || matches!(o, E::Name(n, _) if n.starts_with("old_")) || matches!(o, E::Bi(B::Add, _, a, b) if **a == E::R(dec::SP0) && matches!(**b, E::K(_)))) { same.insert(*v, o.clone()); any = true; return false }
                true
            });
        }
        if !same.is_empty() {
            fn last(e: &E, same: &HashMap<Reg, E>, n: usize) -> Option<E> { let E::R(v) = e else { return None }; let x = same.get(v)?; if n > 500 { return None } Some(match x { E::R(_) => last(x, same, n + 1).unwrap_or_else(|| x.clone()), E::K(_) => x.clone(), _ => dec::subst(x, &mut |e| last(e, same, n + 1)) }) }
            let mut find = |e: &E| last(e, &same, 0);
            for b in &mut d.b { for (_, a) in &mut b.phi { for x in a { x.1 = dec::subst(&x.1, &mut find) } } for x in &mut b.d { dec::each_d(x, &mut |e| *e = dec::subst(e, &mut find)) } dec::each_end(&mut b.end, &mut |e| *e = dec::subst(e, &mut find)) }
        }
        // A switch on something plus or times a constant is a switch on that thing.
        for b in &mut d.b { if let End::Switch(e, c, _) = &mut b.end { for _ in 0..4 { let new = match strip(e) { E::Bi(B::Add, w, x, k) if let E::K(k) = **k => Some(((**x).clone(), c.iter().map(|v| (v.0.wrapping_sub(k) & mask(*w), v.1)).collect::<Vec<_>>())), E::Bi(o @ (B::Shl | B::Mul), _, x, k) if let E::K(k) = **k && k > 0 && (*o == B::Mul || k < 8) => { let f = if *o == B::Mul { k } else { 1 << k }; if f > 1 && c.iter().all(|v| v.0 % f == 0 && v.0 / f < 4096) { Some(((**x).clone(), c.iter().map(|v| (v.0 / f, v.1)).collect())) } else { None } } _ => None }; match new { Some((x, v)) => { *e = x; *c = v; any = true } None => break } } } }
        // A call through a pointer that turned out to be known.
        { let e = d.e; let arm = e.arch == crate::elf::Arch::Arm; for b in &mut d.b { for x in &mut b.d { if let D::Call(_, t, _) = x && let Tgt::Ptr(E::K(a)) = t { let a = if arm { *a & !1 } else { *a }; if e.is_code(a) { *t = Tgt::At(a); any = true } } } } }
        // Branches decided in advance.
        for i in 0..d.b.len() {
            let (gone, end) = match &d.b[i].end { End::If(E::K(v), a, b) => { let (stay, go) = if *v != 0 { (*a, *b) } else { (*b, *a) }; ((stay != go).then_some(go), End::Go(stay)) } End::If(_, a, b) if a == b => (None, End::Go(*a)), End::Switch(E::K(v), c, other) => { let to = c.iter().find(|x| x.0 == *v).map_or(*other, |x| x.1); if to == usize::MAX { continue } let mut v: Vec<usize> = d.succ(i).into_iter().filter(|x| *x != to).collect(); v.dedup(); for g in v { for p in &mut d.b[g].phi { p.1.retain(|x| x.0 != i) } } d.b[i].end = End::Go(to); any = true; continue } _ => continue };
            if let Some(g) = gone { for p in &mut d.b[g].phi { p.1.retain(|x| x.0 != i) } }
            d.b[i].end = end; any = true;
        }
        if any { d.compact() }
        // Bits nobody looks at: old halves of registers, rubbish above narrow values.
        let mut want: HashMap<Reg, u64> = HashMap::default();
        for b in &mut d.b { for x in &mut b.d { match x { D::Let(..) => {} D::St(a, v, w) => { need(a, u64::MAX, &mut want); need(v, mask(*w), &mut want) } D::Call(_, t, v) => { if let Tgt::Ptr(e) = t { need(e, u64::MAX, &mut want) } for e in v { need(e, u64::MAX, &mut want) } } D::Raw(_) => {} } } let ret = if let End::Ret(Some(E::Name(..))) = b.end { false } else { matches!(b.end, End::Ret(_)) }; let _ = ret; dec::each_end(&mut b.end, &mut |e| need(e, u64::MAX, &mut want)) }
        for _ in 0..40 { let was: u64 = want.values().map(|v| v.count_ones() as u64).sum(); for b in &d.b { for x in b.d.iter().rev() { if let D::Let(v, e) = x && let Some(&m) = want.get(v) { need(e, m, &mut want) } } for (v, a) in &b.phi { if let Some(&m) = want.get(v) { for x in a { need(&x.1, m, &mut want) } } } } if want.values().map(|v| v.count_ones() as u64).sum::<u64>() == was { break } }
        for b in &mut d.b { for x in &mut b.d { if let D::Let(v, e) = x && let Some(&m) = want.get(v) && m != u64::MAX { let t = trim(e.clone(), m); if t != *e { *e = t; any = true } } } for (v, a) in &mut b.phi { if let Some(&m) = want.get(v) && m != u64::MAX { for x in a { let t = trim(x.1.clone(), m); if t != x.1 { x.1 = t; any = true } } } } }
        // Uses.
        let mut n: HashMap<Reg, usize> = HashMap::default(); let mut inphi: HashSet<Reg> = HashSet::default();
        fn count(e: &E, n: &mut HashMap<Reg, usize>) { if let E::R(v) = e { *n.entry(*v).or_default() += 1 } e.parts(&mut |p| count(p, n)) }
        // Values reached from something that matters.
        let mut live: HashSet<Reg> = HashSet::default(); let mut work: Vec<Reg> = vec![];
        let mut from: HashMap<Reg, Vec<Reg>> = HashMap::default();
        for b in &mut d.b {
            for (v, a) in &b.phi { let mut s = HashSet::default(); for x in a { dec::regs(&x.1, &mut s); count(&x.1, &mut n); if let E::R(v) = x.1 { inphi.insert(v); } } from.insert(*v, s.into_iter().collect()); }
            for x in &mut b.d { let keep = effects(x); let mut s = HashSet::default(); dec::each_d(x, &mut |e| { dec::regs(e, &mut s); count(e, &mut n) }); match x { D::Let(v, _) => { from.insert(*v, s.into_iter().collect()); } _ if keep => work.extend(s), _ => {} } }
            let mut s = HashSet::default(); dec::each_end(&mut b.end, &mut |e| { dec::regs(e, &mut s); count(e, &mut n) }); work.extend(s);
        }
        while let Some(v) = work.pop() { if live.insert(v) && let Some(f) = from.get(&v) { work.extend(f) } }
        for b in &mut d.b {
            b.phi.retain(|p| live.contains(&p.0) || { any = true; false });
            b.d.retain_mut(|x| match x { D::Let(v, _) if !live.contains(v) => { any = true; false } D::Call(r, ..) => { if r.is_some_and(|v| !live.contains(&v)) { *r = None; } true } _ => true });
        }
        // Write a value where it is used, if that is the only place or the value is trivial.
        let small = |e: &E| pure(e) && match e { E::Bi(B::Add | B::Sub, _, a, b) => matches!(**a, E::R(_)) && matches!(**b, E::K(_)), E::Un(U::Zx | U::Sx, _, a) => matches!(**a, E::R(_)), E::Bi(B::Shl, _, a, b) => matches!(**a, E::R(_)) && matches!(**b, E::K(1..=3)), _ => false };
        let mut move_: HashMap<Reg, E> = HashMap::default();
        for b in &d.b { for x in &b.d { if let D::Let(v, e) = x && pure(e) && (small(e) && !inphi.contains(v) || n.get(v) == Some(&1) && !inphi.contains(v) && e.size() < 60 && !matches!(e, E::Name(..))) { move_.insert(*v, e.clone()); } } }
        if !move_.is_empty() {
            any = true;
            let put = |e: &mut E| { for _ in 0..200 { let mut hit = false; *e = dec::subst(e, &mut |x| if let E::R(v) = x { let r = move_.get(v).cloned(); hit |= r.is_some(); r } else { None }); if !hit { break } } };
            for b in &mut d.b { for (_, a) in &mut b.phi { for x in a { put(&mut x.1) } } b.d.retain(|x| !matches!(x, D::Let(v, _) if move_.contains_key(v))); for x in &mut b.d { dec::each_d(x, &mut |e| put(e)) } dec::each_end(&mut b.end, &mut |e| put(e)) }
        }
        // Writing small values in several places changed how often others are used.
        n.clear(); for b in &mut d.b { for (_, a) in &b.phi { for x in a { count(&x.1, &mut n) } } for x in &mut b.d { dec::each_d(x, &mut |e| count(e, &mut n)) } dec::each_end(&mut b.end, &mut |e| count(e, &mut n)) }
        // Loads and call results: only within a block, and only if nothing in between could change them.
        for b in &mut d.b {
            let mut i = 0;
            while i < b.d.len() {
                let (v, e) = match &b.d[i] { D::Let(v, e) if !pure(e) || matches!(e, E::Name(..)) => (*v, e.clone()), _ => { i += 1; continue } };
                if n.get(&v) != Some(&1) || inphi.contains(&v) || e.size() > 40 { i += 1; continue }
                let mut done = false;
                for j in i + 1..=b.d.len() {
                    let mut has = false;
                    let mut chk = |x: &mut E| has |= x.has(&|q| *q == E::R(v));
                    if j == b.d.len() { dec::each_end(&mut b.end, &mut chk) } else { dec::each_d(&mut b.d[j], &mut chk) }
                    let mut put = |x: &mut E| *x = dec::subst(x, &mut |q| if *q == E::R(v) { Some(e.clone()) } else { None });
                    if has { if j == b.d.len() { dec::each_end(&mut b.end, &mut put) } else { dec::each_d(&mut b.d[j], &mut put) } done = true; break }
                    if j < b.d.len() && matches!(b.d[j], D::St(..) | D::Call(..) | D::Raw(_)) && !pure(&e) { break }
                }
                if done { b.d.remove(i); any = true } else { i += 1 }
            }
        }
        // Straight-line blocks become one.
        let preds = d.preds();
        for i in 0..d.b.len() { while let End::Go(t) = d.b[i].end && t != i && t != 0 && preds[t].len() == 1 && d.b[t].phi.is_empty() && !(d.b[t].d.is_empty() && d.b[t].end == End::Go(t)) { let mut o = std::mem::replace(&mut d.b[t], dec::Blk { ip: 0, code: vec![], d: vec![], end: End::Stop, phi: vec![] }); d.b[i].d.append(&mut o.d); d.b[i].end = o.end; for b in &mut d.b { for p in &mut b.phi { for x in &mut p.1 { if x.0 == t { x.0 = i } } } } any = true } }
        d.compact();
        if !any || round > 24 { break }
    }
    let _ = (VAL, Tgt::At(0));
}
