//! x86 instructions, 64 and 32 bit, in the common language.
use crate::ir::{self, *};
use iced_x86::{ConditionCode as CC, Instruction, Mnemonic as M, OpKind, Register as R};

/// `plain`: for reading, not running. Calls and returns then leave the stack alone.
struct L<'a> { o: &'a mut Vec<S>, z: u8, plain: bool }
/// The old floating-point unit: eight registers, control word, status word.
pub const ST: Reg = 192; pub const CW: Reg = 200; const SW: Reg = 201;
fn xl(n: u32) -> Reg { FP + n as Reg }
fn xh(n: u32) -> Reg { FP + HI + n as Reg }
fn part(e: E, s: u64, w: u8) -> E { un(U::Zx, w, bi(B::Shr, 8, e, k(s))) }
fn cc(c: CC) -> Option<E> { Some(E::Cc(match c { CC::o => C::O, CC::no => C::No, CC::b => C::B, CC::ae => C::Ae, CC::e => C::Z, CC::ne => C::Nz, CC::be => C::Be, CC::a => C::A, CC::s => C::S, CC::ns => C::Ns, CC::p => C::P, CC::np => C::Np, CC::l => C::L, CC::ge => C::Ge, CC::le => C::Le, CC::g => C::G, _ => return None }, 0)) }

pub fn lift(i: &Instruction, z: u8, plain: bool, o: &mut Vec<S>) {
    let n = o.len();
    let mut l = L { o, z, plain };
    if l.one(i).is_none() { o.truncate(n); o.push(S::No(format!("{:?}", i.mnemonic()).to_lowercase())) }
}
impl L<'_> {
    fn get_reg(&self, g: R) -> Option<E> {
        if g.is_gpr() { let n = g.full_register().number() as Reg; return Some(if matches!(g, R::AH | R::BH | R::CH | R::DH) { bi(B::Shr, 8, r(n), k(8)) } else { r(n) }) }
        if g.is_xmm() { return Some(r(xl(g.number() as u32))) }
        None
    }
    fn set_reg(&mut self, g: R, e: E) -> Option<()> {
        if !g.is_gpr() { return None }
        let n = g.full_register().number() as Reg;
        let e = match g.size() {
            8 => e, 4 => un(U::Zx, 4, e),
            2 => bi(B::Or, self.z, bi(B::And, self.z, r(n), k(!0xffff & mask(self.z))), un(U::Zx, 2, e)),
            _ if matches!(g, R::AH | R::BH | R::CH | R::DH) => bi(B::Or, self.z, bi(B::And, self.z, r(n), k(!0xff00 & mask(self.z))), bi(B::Shl, self.z, un(U::Zx, 1, e), k(8))),
            _ => bi(B::Or, self.z, bi(B::And, self.z, r(n), k(!0xff & mask(self.z))), un(U::Zx, 1, e)),
        };
        self.o.push(S::Set(n, e));
        Some(())
    }
    fn ea(&self, i: &Instruction) -> Option<E> {
        let z = self.z;
        if i.memory_base() == R::RIP { return Some(k(i.memory_displacement64())) }
        let mut a = k(0);
        if i.memory_base() != R::None { a = self.get_reg(i.memory_base())? }
        if i.memory_index() != R::None { let x = self.get_reg(i.memory_index())?; if !x.fits(8) && false { return None } a = bi(B::Add, z, a, bi(B::Mul, z, x, k(i.memory_index_scale() as u64))) }
        let a = bi(B::Add, z, a, k(i.memory_displacement64() & mask(z)));
        let a = if z == 8 && i.memory_base().size() == 4 { un(U::Zx, 4, a) } else { a };
        match i.segment_prefix() { R::FS if z == 8 => Some(bi(B::Add, 8, a, r(TMP + 15))), R::GS if z == 4 => Some(bi(B::Add, 4, a, r(TMP + 15))), R::FS | R::GS => None, _ => Some(a) }
    }
    fn size(&self, i: &Instruction, n: u32) -> u8 { match i.op_kind(n) { OpKind::Register => i.op_register(n).size() as u8, OpKind::Memory => i.memory_size().size() as u8, _ => if n > 0 { self.size(i, 0) } else { self.z } } }
    /// Operand `n`; only its low bytes, as many as it has, mean anything.
    fn get(&self, i: &Instruction, n: u32) -> Option<E> { Some(match i.op_kind(n) { OpKind::Register => self.get_reg(i.op_register(n))?, OpKind::Memory => ld(self.ea(i)?, self.size(i, n)), OpKind::NearBranch64 | OpKind::NearBranch32 => k(i.near_branch_target()), _ => k(i.immediate(n)) }) }
    fn put(&mut self, i: &Instruction, n: u32, e: E) -> Option<()> { if i.op_kind(n) == OpKind::Memory { let a = self.ea(i)?; let w = self.size(i, n); self.o.push(S::St(a, e, w)); Some(()) } else { self.set_reg(i.op_register(n), e) } }
    fn fl(&mut self, op: Fo, w: u8, a: E, b: E, c: E) { self.o.push(S::Fl(0, Box::new(Fl { op, w, a, b, c }))) }
    /// A value used more than once, kept if working it out twice could differ or cost.
    fn hold(&mut self, t: Reg, e: E) -> E { if matches!(e, E::K(_)) { e } else { self.o.push(S::Set(TMP + t, e)); r(TMP + t) } }
    fn push(&mut self, e: E) { let z = self.z; let e = if e.has(&|x| *x == E::R(4)) { self.hold(9, e) } else { e }; self.o.push(S::Set(4, bi(B::Sub, z, r(4), k(z as u64)))); self.o.push(S::St(r(4), e, z)) }
    fn wide(&mut self, n: u8, lo: E, hi: E) -> Option<()> { match n { 1 => return None, 2 => { self.o.push(S::Set(TMP + 6, hi)); self.set_reg(R::AX, lo)?; self.set_reg(R::DX, r(TMP + 6))? } _ => { self.o.push(S::Set(TMP + 6, un(U::Zx, n, hi))); self.o.push(S::Set(0, un(U::Zx, n, lo))); self.o.push(S::Set(2, r(TMP + 6))) } } Some(()) }
    fn one(&mut self, i: &Instruction) -> Option<()> {
        let m = i.mnemonic(); let z = self.z;
        let n = if i.op_count() > 0 { self.size(i, 0) } else { z };
        let carry = || E::Cc(C::B, 0);
        match m {
            m if format!("{m:?}").starts_with('F') || matches!(m, M::Wait | M::Sahf) => self.x87(i)?,
            M::Nop | M::Endbr64 | M::Endbr32 | M::Pause | M::Prefetcht0 | M::Prefetcht1 | M::Prefetcht2 | M::Prefetchnta | M::Prefetchw | M::Lfence | M::Mfence | M::Sfence | M::Emms | M::Vzeroupper => {}
            M::Mov if i.op1_kind() != OpKind::Register || i.op1_register().is_gpr() => { if i.op0_kind() == OpKind::Register && !i.op0_register().is_gpr() { return None } let v = self.get(i, 1)?; self.put(i, 0, v)? }
            M::Lea => { let a = self.ea(i)?; self.set_reg(i.op0_register(), a)? }
            M::Movzx => { let w = self.size(i, 1); let v = self.get(i, 1)?; self.set_reg(i.op0_register(), un(U::Zx, w, v))? }
            M::Movsx | M::Movsxd => { let w = self.size(i, 1); let v = self.get(i, 1)?; self.set_reg(i.op0_register(), un(U::Sx, w, v))? }
            M::Push => { let v = self.get(i, 0)?; let v = if i.op0_kind() == OpKind::Memory || v.known().is_some() { v } else { v }; self.push(v) }
            M::Pop => { self.o.push(S::Set(TMP + 9, ld(r(4), z))); self.o.push(S::Set(4, bi(B::Add, z, r(4), k(z as u64)))); self.put(i, 0, r(TMP + 9))? }
            M::Leave => { self.o.push(S::Set(4, bi(B::Add, z, r(5), k(z as u64)))); self.o.push(S::Set(5, ld(r(5), z))) }
            M::Xchg => { let (a, b) = (self.get(i, 0)?, self.get(i, 1)?); let a = self.hold(0, a); let b = self.hold(1, b); self.put(i, 0, b)?; self.put(i, 1, a)? }
            M::Xadd => { let (a, b) = (self.get(i, 0)?, self.get(i, 1)?); let a = self.hold(0, a); let b = self.hold(1, b); self.fl(Fo::Add, n, a.clone(), b.clone(), k(0)); self.put(i, 1, a.clone())?; self.put(i, 0, bi(B::Add, n, a, b))? }
            M::Cmpxchg => {
                let d = self.get(i, 0)?; let d = self.hold(0, d); let s = self.get(i, 1)?; let s = self.hold(1, s);
                self.fl(Fo::Sub, n, r(0), d.clone(), k(0));
                let c = self.hold(2, E::Cc(C::Z, 0));
                self.put(i, 0, sel(c.clone(), s, d.clone()))?;
                let g = [R::AL, R::AX, R::EAX, R::RAX][n.trailing_zeros() as usize]; let old = self.get_reg(g)?; self.set_reg(g, sel(c, old, d))?
            }
            M::Bswap => { let v = self.get(i, 0)?; self.put(i, 0, un(U::Bswap, n, v))? }
            M::Movbe => { let v = self.get(i, 1)?; self.put(i, 0, un(U::Bswap, n, v))? }
            M::Cbw => self.set_reg(R::AX, un(U::Sx, 1, r(0)))?, M::Cwde => self.set_reg(R::EAX, un(U::Sx, 2, r(0)))?, M::Cdqe => self.o.push(S::Set(0, un(U::Sx, 4, r(0)))),
            M::Cwd => self.set_reg(R::DX, bi(B::Sar, 2, r(0), k(15)))?, M::Cdq => self.set_reg(R::EDX, bi(B::Sar, 4, r(0), k(31)))?, M::Cqo => self.o.push(S::Set(2, bi(B::Sar, 8, r(0), k(63)))),
            M::Clc | M::Stc | M::Cmc => { let c = match m { M::Clc => k(0), M::Stc => k(1), _ => ir::not(carry()) }; self.fl(Fo::LogicC, 1, k(1), k(0), c) } M::Cld => {}
            M::Add | M::Sub | M::And | M::Or | M::Xor | M::Adc | M::Sbb => {
                let same = i.op0_kind() == OpKind::Register && i.op1_kind() == OpKind::Register && i.op0_register() == i.op1_register();
                if same && matches!(m, M::Xor | M::Sub) { self.set_reg(i.op0_register(), k(0))?; self.fl(Fo::Logic, n, k(0), k(0), k(0)); return Some(()) }
                let (a, b) = (self.get(i, 0)?, self.get(i, 1)?);
                let mem = i.op0_kind() == OpKind::Memory || i.op1_kind() == OpKind::Memory;
                let (a, b) = if mem { if i.op0_kind() == OpKind::Memory { (self.hold(0, a), b) } else { (a, self.hold(1, b)) } } else { (a, b) };
                // `sbb r, r` spreads the borrow over the whole register.
                if same && m == M::Sbb { let c = self.hold(2, carry()); self.set_reg(i.op0_register(), un(U::Neg, n, c.clone()))?; self.fl(Fo::Sbb, n, k(0), k(0), c); return Some(()) }
                let (e, f) = match m {
                    M::Add => (bi(B::Add, n, a.clone(), b.clone()), (Fo::Add, a, b, k(0))), M::Sub => (bi(B::Sub, n, a.clone(), b.clone()), (Fo::Sub, a, b, k(0))),
                    M::Adc => { let c = self.hold(2, carry()); (bi(B::Add, n, bi(B::Add, n, a.clone(), b.clone()), c.clone()), (Fo::Adc, a, b, c)) } M::Sbb => { let c = self.hold(2, carry()); (bi(B::Sub, n, bi(B::Sub, n, a.clone(), b.clone()), c.clone()), (Fo::Sbb, a, b, c)) }
                    _ => { let e = bi(match m { M::And => B::And, M::Or => B::Or, _ => B::Xor }, n, a, b); (e.clone(), (Fo::Logic, e, k(0), k(0))) }
                };
                let e = self.hold(3, e);
                // The result is what logic flags test, and it is already worked out.
                let f = if f.0 == Fo::Logic { (Fo::Logic, e.clone(), k(0), k(0)) } else { f };
                self.fl(f.0, n, f.1, f.2, f.3); self.put(i, 0, e)?
            }
            M::Cmp => { let (a, b) = (self.get(i, 0)?, self.get(i, 1)?); self.fl(Fo::Sub, n, a, b, k(0)) }
            M::Test => { let (a, b) = (self.get(i, 0)?, self.get(i, 1)?); self.fl(Fo::Logic, n, if a == b { a } else { bi(B::And, n, a, b) }, k(0), k(0)) }
            M::Inc | M::Dec => { let a = self.get(i, 0)?; let a = self.hold(0, a); let c = self.hold(2, carry()); let e = bi(if m == M::Inc { B::Add } else { B::Sub }, n, a.clone(), k(1)); let e = self.hold(3, e); let top = 1u64 << (n as u32 * 8 - 1); self.fl(Fo::LogicC, n, e.clone(), bi(B::Eq, n, a, k(if m == M::Inc { top - 1 } else { top })), c); self.put(i, 0, e)? }
            M::Neg => { let a = self.get(i, 0)?; let a = self.hold(0, a); self.fl(Fo::Sub, n, k(0), a.clone(), k(0)); self.put(i, 0, un(U::Neg, n, a))? }
            M::Not => { let a = self.get(i, 0)?; self.put(i, 0, un(U::Not, n, a))? }
            M::Imul if i.op_count() > 1 => {
                let (a, b) = if i.op_count() == 2 { (self.get(i, 0)?, self.get(i, 1)?) } else { (self.get(i, 1)?, k(i.immediate(2))) };
                let (a, b) = (self.hold(0, a), self.hold(1, b));
                let e = bi(B::Mul, n, a.clone(), b.clone()); let e = self.hold(3, e);
                // Overflow: the high half is not just the sign of the low one.
                let c = bi(B::Ne, n, bi(B::MulHS, n, a, b), bi(B::Sar, n, e.clone(), k(n as u64 * 8 - 1)));
                self.fl(Fo::LogicC, n, e.clone(), c.clone(), c); self.set_reg(i.op0_register(), e)?
            }
            M::Mul | M::Imul => {
                let b = self.get(i, 0)?; let b = self.hold(1, b); let s = m == M::Imul;
                if n == 1 { let f = |e: E| if s { un(U::Sx, 1, e) } else { un(U::Zx, 1, e) }; let e = bi(B::Mul, 2, f(r(0)), f(b)); let e = self.hold(3, e); let c = if s { bi(B::Ne, 2, un(U::Sx, 1, e.clone()), e.clone()) } else { bi(B::Ne, 2, bi(B::Shr, 2, e.clone(), k(8)), k(0)) }; self.fl(Fo::LogicC, 2, e.clone(), c.clone(), c); return self.set_reg(R::AX, e) }
                let lo = bi(B::Mul, n, r(0), b.clone()); let hi = bi(if s { B::MulHS } else { B::MulHU }, n, r(0), b);
                let lo = self.hold(3, lo); let hi = self.hold(4, hi);
                let c = if s { bi(B::Ne, n, hi.clone(), bi(B::Sar, n, lo.clone(), k(n as u64 * 8 - 1))) } else { bi(B::Ne, n, hi.clone(), k(0)) };
                self.fl(Fo::LogicC, n, lo.clone(), c.clone(), c); self.wide(n, lo, hi)?
            }
            M::Div | M::Idiv => {
                let b = self.get(i, 0)?; let b = self.hold(1, b); let s = m == M::Idiv;
                if n == 1 { let a = if s { un(U::Sx, 2, r(0)) } else { un(U::Zx, 2, r(0)) }; let b = if s { un(U::Sx, 1, b) } else { un(U::Zx, 1, b) }; let (q, m) = if s { (B::DivS, B::RemS) } else { (B::DivU, B::RemU) }; let q = bi(q, 4, a.clone(), b.clone()); let m = bi(m, 4, a, b); return self.set_reg(R::AX, bi(B::Or, 4, un(U::Zx, 1, q), bi(B::Shl, 4, un(U::Zx, 1, m), k(8)))) }
                let mk = |rem: bool| E::Div2(s, rem, n, Box::new([r(2), r(0), b.clone()]));
                let q = self.hold(3, mk(false)); let m = self.hold(4, mk(true)); self.wide(n, q, m)?
            }
            M::Shl | M::Sal | M::Shr | M::Sar | M::Rol | M::Ror | M::Rcl | M::Rcr => {
                let bitsn = n as u64 * 8; let lim = if n == 8 { 63 } else { 31 };
                let c = self.get(i, 1)?; let c = bi(B::And, 1, c, k(lim));
                if c == k(0) { let a = self.get(i, 0)?; return self.put(i, 0, a) }
                let a = self.get(i, 0)?; let a = self.hold(0, a);
                if matches!(m, M::Rcl | M::Rcr) { let one = c.known()? == 1; if !one { return None } let cf = self.hold(2, carry()); let (e, nc) = if m == M::Rcr { (bi(B::Or, n, bi(B::Shr, n, a.clone(), k(1)), bi(B::Shl, n, cf, k(bitsn - 1))), bi(B::And, 1, a, k(1))) } else { (bi(B::Or, n, bi(B::Shl, n, a.clone(), k(1)), cf), bi(B::And, 1, bi(B::Shr, n, a, k(bitsn - 1)), k(1))) }; let e = self.hold(3, e); self.fl(Fo::LogicC, n, e.clone(), E::Cc(C::O, 0), nc); return self.put(i, 0, e) }
                let known = c.known(); let c = if known.is_some() { c } else { self.hold(1, c) };
                let (e, nc) = match m {
                    M::Shl | M::Sal => (bi(B::Shl, n, a.clone(), c.clone()), match known { Some(c) if c <= bitsn => bi(B::And, 1, bi(B::Shr, n, a.clone(), k(bitsn - c)), k(1)), _ => bi(B::And, 1, bi(B::Shr, n, a.clone(), bi(B::Sub, 1, k(bitsn), c.clone())), k(1)) }),
                    M::Shr => (bi(B::Shr, n, a.clone(), c.clone()), bi(B::And, 1, bi(B::Shr, n, a.clone(), bi(B::Sub, 1, c.clone(), k(1))), k(1))), M::Sar => (bi(B::Sar, n, a.clone(), c.clone()), bi(B::And, 1, bi(B::Sar, n, a.clone(), bi(B::Sub, 1, c.clone(), k(1))), k(1))),
                    M::Rol => { let e = match known { Some(c) => bi(B::Ror, n, a.clone(), k((bitsn - c % bitsn) % bitsn)), None => bi(B::Ror, n, a.clone(), un(U::Neg, 1, c.clone())) }; let e = self.hold(3, e); (e.clone(), bi(B::And, 1, e, k(1))) }
                    _ => { let e = bi(B::Ror, n, a.clone(), c.clone()); let e = self.hold(3, e); (e.clone(), bi(B::Shr, n, e, k(bitsn - 1))) }
                };
                let e = self.hold(3, e);
                let over = match m { M::Shl | M::Sal => bi(B::Ne, 1, bi(B::Shr, n, e.clone(), k(bitsn - 1)), nc.clone()), M::Shr => bi(B::Shr, n, a, k(bitsn - 1)), M::Sar => k(0), M::Rol => bi(B::Ne, 1, bi(B::Shr, n, e.clone(), k(bitsn - 1)), nc.clone()), _ => bi(B::Ne, 1, bi(B::And, 1, bi(B::Shr, n, e.clone(), k(bitsn - 2)), k(1)), nc.clone()) };
                // Rotations change only carry and overflow.
                let turn = matches!(m, M::Rol | M::Ror);
                let f = S::Fl(0, Box::new(if turn { Fl { op: Fo::Bits, w: n, a: bi(B::Or, 1, bi(B::Or, 1, bi(B::Shl, 1, E::Cc(C::S, 0), k(3)), bi(B::Shl, 1, E::Cc(C::Z, 0), k(2))), bi(B::Or, 1, bi(B::Shl, 1, nc, k(1)), over)), b: k(0), c: k(0) } } else { Fl { op: Fo::LogicC, w: n, a: e.clone(), b: over, c: nc } }));
                // A count of zero changes no flag. Nothing real depends on that, so reading ignores it.
                if known.is_some() || self.plain { self.o.push(f) } else { self.o.push(S::If(bi(B::Ne, 1, c, k(0)), vec![f])) }
                self.put(i, 0, e)?
            }
            M::Shld | M::Shrd => {
                let (a, s) = (self.get(i, 0)?, self.get(i, 1)?); let a = self.hold(0, a); let s = self.hold(1, s); let b = n as u64 * 8;
                let c = self.get(i, 2)?; let c = bi(B::And, 1, c, k(if n == 8 { 63 } else { 31 }));
                let back = bi(B::Sub, 1, k(b), c.clone());
                // Shifting by the full width gives zero here, so a count of zero needs no special case.
                let e = if m == M::Shld { bi(B::Or, n, bi(B::Shl, n, a.clone(), c.clone()), bi(B::Shr, n, s, back)) } else { bi(B::Or, n, bi(B::Shr, n, a, c), bi(B::Shl, n, s, back)) };
                let e = self.hold(3, e); self.fl(Fo::LogicC, n, e.clone(), k(0), k(0)); self.put(i, 0, e)?
            }
            M::Bt | M::Bts | M::Btr | M::Btc => {
                if i.op0_kind() == OpKind::Memory && i.op1_kind() == OpKind::Register {
                    let c = self.get(i, 1)?; let c = un(U::Sx, n, c); let a = bi(B::Add, z, self.ea(i)?, bi(B::Sar, 8, c.clone(), k(3))); let a = self.hold(4, a); let c = bi(B::And, 1, c, k(7)); let c = self.hold(5, c); let v = self.hold(0, ld(a.clone(), 1)); let one = bi(B::Shl, 1, k(1), c.clone());
                    self.bitflag(bi(B::And, 1, bi(B::Shr, 1, v.clone(), c), k(1)));
                    if m != M::Bt { let e = match m { M::Bts => bi(B::Or, 1, v, one), M::Btr => bi(B::And, 1, v, un(U::Not, 1, one)), _ => bi(B::Xor, 1, v, one) }; self.o.push(S::St(a, e, 1)) }
                } else {
                    let v = self.get(i, 0)?; let v = self.hold(0, v); let c = self.get(i, 1)?; let c = bi(B::And, 1, c, k(n as u64 * 8 - 1)); let c = self.hold(1, c); let one = bi(B::Shl, n, k(1), c.clone());
                    self.bitflag(bi(B::And, n, bi(B::Shr, n, v.clone(), c), k(1)));
                    if m != M::Bt { self.put(i, 0, match m { M::Bts => bi(B::Or, n, v, one), M::Btr => bi(B::And, n, v, un(U::Not, n, one)), _ => bi(B::Xor, n, v, one) })? }
                }
            }
            M::Bsf | M::Bsr => { let v = self.get(i, 1)?; let v = self.hold(0, v); let old = self.get_reg(i.op0_register())?; let e = if m == M::Bsf { un(U::Ctz, n, v.clone()) } else { bi(B::Xor, n, un(U::Clz, n, v.clone()), k(n as u64 * 8 - 1)) }; self.set_reg(i.op0_register(), sel(bi(B::Ne, n, v.clone(), k(0)), e, old))?; self.fl(Fo::Logic, n, v, k(0), k(0)) }
            M::Tzcnt | M::Lzcnt => { let v = self.get(i, 1)?; let v = self.hold(0, v); let e = un(if m == M::Tzcnt { U::Ctz } else { U::Clz }, n, v.clone()); let e = self.hold(3, e); self.set_reg(i.op0_register(), e.clone())?; self.fl(Fo::LogicC, n, e, k(0), bi(B::Eq, n, v, k(0))) }
            M::Popcnt => { let v = self.get(i, 1)?; let v = self.hold(0, v); self.set_reg(i.op0_register(), un(U::Pop, n, v.clone()))?; self.fl(Fo::Logic, n, v, k(0), k(0)) }
            M::Shlx | M::Shrx | M::Sarx => { let a = self.get(i, 1)?; let c = self.get_reg(i.op2_register())?; let c = bi(B::And, 1, c, k(if n == 8 { 63 } else { 31 })); self.set_reg(i.op0_register(), bi(match m { M::Shlx => B::Shl, M::Shrx => B::Shr, _ => B::Sar }, n, a, c))? }
            M::Rorx => { let a = self.get(i, 1)?; self.set_reg(i.op0_register(), bi(B::Ror, n, a, k(i.immediate(2) & (n as u64 * 8 - 1))))? }
            M::Andn => { let e = bi(B::And, n, un(U::Not, n, self.get(i, 1)?), self.get(i, 2)?); let e = self.hold(3, e); self.fl(Fo::Logic, n, e.clone(), k(0), k(0)); self.set_reg(i.op0_register(), e)? }
            M::Bzhi => { let a = self.get(i, 1)?; let c = un(U::Zx, 1, self.get_reg(i.op2_register())?); let c = self.hold(1, c); let e = bi(B::And, n, a, bi(B::Sub, n, bi(B::Shl, n, k(1), c.clone()), k(1))); let e = self.hold(3, e); self.fl(Fo::LogicC, n, e.clone(), k(0), bi(B::LeU, 8, k(n as u64 * 8), c)); self.set_reg(i.op0_register(), e)? }
            M::Blsr | M::Blsi | M::Blsmsk => { let a = self.get(i, 1)?; let a = self.hold(0, a); let e = match m { M::Blsr => bi(B::And, n, a.clone(), bi(B::Sub, n, a.clone(), k(1))), M::Blsi => bi(B::And, n, a.clone(), un(U::Neg, n, a.clone())), _ => bi(B::Xor, n, a.clone(), bi(B::Sub, n, a.clone(), k(1))) }; let e = self.hold(3, e); let c = bi(if m == M::Blsi { B::Ne } else { B::Eq }, n, a, k(0)); self.fl(Fo::LogicC, n, e.clone(), k(0), c); self.set_reg(i.op0_register(), e)? }
            M::Mulx => { let b = self.get(i, 2)?; let b = self.hold(1, b); let (lo, hi) = (bi(B::Mul, n, r(2), b.clone()), bi(B::MulHU, n, r(2), b)); let hi = self.hold(4, hi); self.set_reg(i.op1_register(), lo)?; self.set_reg(i.op0_register(), hi)? }
            M::Jmp => { let t = self.goal(i)?; self.o.push(S::Jmp(t)) }
            M::Call => { let t = self.goal(i)?; if !self.plain { let t = if let To::Reg(e) = t { To::Reg(self.hold(8, e)) } else { t }; self.o.push(S::Set(4, bi(B::Sub, z, r(4), k(z as u64)))); self.o.push(S::St(r(4), k(i.next_ip()), z)); self.o.push(S::Call(t)) } else { self.o.push(S::Call(t)) } }
            M::Ret => { if self.plain { self.o.push(S::Ret) } else { let by = if i.op_count() > 0 { i.immediate(0) } else { 0 }; self.o.push(S::Set(TMP + 8, ld(r(4), z))); self.o.push(S::Set(4, bi(B::Add, z, r(4), k(z as u64 + by)))); self.o.push(S::Jmp(To::Reg(r(TMP + 8)))) } }
            _ if i.is_jcc_short_or_near() => { let c = cc(i.condition_code())?; self.o.push(S::Br(c, i.near_branch_target())) }
            _ if i.condition_code() != CC::None && i.op_count() == 1 => { let c = cc(i.condition_code())?; self.put(i, 0, c)? }
            _ if i.condition_code() != CC::None && i.op_count() == 2 => { let c = cc(i.condition_code())?; let v = self.get(i, 1)?; let old = self.get_reg(i.op0_register())?; self.set_reg(i.op0_register(), sel(c, v, old))? }
            _ if i.is_string_instruction() => return self.string(i),
            _ => return self.vector(i),
        }
        Some(())
    }
    /// `bt` changes only the carry.
    fn bitflag(&mut self, c: E) { self.fl(Fo::Bits, 1, bi(B::Or, 1, bi(B::Or, 1, bi(B::Shl, 1, E::Cc(C::S, 0), k(3)), bi(B::Shl, 1, E::Cc(C::Z, 0), k(2))), bi(B::Shl, 1, c, k(1))), k(0), k(0)) }
    fn goal(&mut self, i: &Instruction) -> Option<To> { Some(if matches!(i.op0_kind(), OpKind::NearBranch64 | OpKind::NearBranch32) { To::At(i.near_branch_target()) } else { To::Reg(self.get(i, 0)?) }) }
    fn string(&mut self, i: &Instruction) -> Option<()> {
        let z = self.z; let m = i.mnemonic();
        let n = match m { M::Movsb | M::Stosb | M::Lodsb | M::Scasb | M::Cmpsb => 1u8, M::Movsw | M::Stosw => 2, M::Movsd | M::Stosd | M::Lodsd => 4, _ => 8 };
        let rep = i.has_rep_prefix() || i.has_repne_prefix();
        let step = |l: &mut Self, g: Reg| l.o.push(S::Set(g, bi(B::Add, z, r(g), k(n as u64))));
        let stos = matches!(m, M::Stosb | M::Stosw | M::Stosd | M::Stosq); let movs = matches!(m, M::Movsb | M::Movsw | M::Movsd | M::Movsq);
        if !rep {
            if stos { self.o.push(S::St(r(7), r(0), n)); step(self, 7) } else if movs { self.o.push(S::St(r(7), ld(r(6), n), n)); step(self, 7); step(self, 6) } else if matches!(m, M::Lodsb | M::Lodsd | M::Lodsq) { let g = match n { 1 => R::AL, 4 => R::EAX, _ => R::RAX }; self.set_reg(g, ld(r(6), n))?; step(self, 6) } else { return None }
            return Some(());
        }
        // Repeated: one operation on the whole block, as memcpy and memset are.
        let name = if movs { "movs" } else if stos { "stos" } else { return None };
        self.o.push(S::Set(TMP + 10, E::Name(format!("{name}{}", n * 8), vec![r(7), if movs { r(6) } else { r(0) }, r(1)])));
        let len = bi(B::Mul, z, r(1), k(n as u64));
        self.o.push(S::Set(7, bi(B::Add, z, r(7), len.clone())));
        if movs { self.o.push(S::Set(6, bi(B::Add, z, r(6), len))) }
        self.o.push(S::Set(1, k(0)));
        Some(())
    }
    /// The source operand of a vector instruction, both halves.
    fn src(&mut self, i: &Instruction, n: u32) -> Option<(E, E)> { if i.op_kind(n) == OpKind::Register { let g = i.op_register(n); if !g.is_xmm() { return None } let g = g.number() as u32; Some((r(xl(g)), r(xh(g)))) } else { let a = self.ea(i)?; let a = self.hold(4, a); let w = i.memory_size().size(); let lo = ld(a.clone(), w.min(8) as u8); Some((lo, if w == 16 { ld(bi(B::Add, self.z, a, k(8)), 8) } else { k(0) })) } }
    fn vector(&mut self, i: &Instruction) -> Option<()> {
        let m = i.mnemonic();
        if i.op_count() == 0 || (0..i.op_count()).any(|k| i.op_kind(k) == OpKind::Register && { let g = i.op_register(k); !g.is_gpr() && !g.is_xmm() }) || format!("{m:?}").starts_with('V') { return None }
        let store = i.op0_kind() == OpKind::Memory; let z = self.z;
        let d = i.op0_register(); let dx = !store && d.is_xmm(); let dn = if dx { d.number() as u32 } else { 0 };
        let (dl, dh) = (xl(dn), xh(dn));
        let imm = if i.op_count() == 3 { i.immediate(2) as u32 } else { 0 };
        let set2 = |l: &mut Self, a: E, b: E| { l.o.push(S::Set(TMP + 5, a)); l.o.push(S::Set(dh, b)); l.o.push(S::Set(dl, r(TMP + 5))) };
        let low = |n: u8, v: E| if n == 8 { v } else { bi(B::Or, 8, bi(B::And, 8, r(dl), k(!mask(n))), un(U::Zx, n, v)) };
        match m {
            M::Movaps | M::Movups | M::Movdqa | M::Movdqu | M::Movapd | M::Movupd | M::Lddqu | M::Movntdq | M::Movntps => {
                let (a, b) = self.src(i, 1)?;
                if store { let p = self.ea(i)?; let q = bi(B::Add, z, p.clone(), k(8)); self.o.push(S::St(p, a, 8)); self.o.push(S::St(q, b, 8)) } else if i.op1_kind() == OpKind::Memory { set2(self, a, b) } else { self.o.push(S::Set(dl, a)); self.o.push(S::Set(dh, b)) }
                return Some(());
            }
            M::Movd | M::Movq => { let n = if m == M::Movd { 4 } else { 8 }; let v = if i.op1_kind() == OpKind::Memory { ld(self.ea(i)?, n) } else { self.get(i, 1)? }; let v = un(U::Zx, n, v); if dx { self.o.push(S::Set(dl, v)); self.o.push(S::Set(dh, k(0))) } else { self.put(i, 0, v)? } return Some(()) }
            M::Movss | M::Movsd => { let n = if m == M::Movss { 4 } else { 8 }; if store { let p = self.ea(i)?; let v = self.get(i, 1)?; self.o.push(S::St(p, v, n)) } else if i.op1_kind() == OpKind::Memory { let v = ld(self.ea(i)?, n); self.o.push(S::Set(dl, v)); self.o.push(S::Set(dh, k(0))) } else { let v = self.get(i, 1)?; self.o.push(S::Set(dl, low(n, v))) } return Some(()) }
            M::Movhps | M::Movhpd => { if store { let p = self.ea(i)?; let g = i.op1_register().number() as u32; self.o.push(S::St(p, r(xh(g)), 8)) } else { let v = ld(self.ea(i)?, 8); self.o.push(S::Set(dh, v)) } return Some(()) }
            M::Movlps | M::Movlpd => { if store { let p = self.ea(i)?; let v = self.get(i, 1)?; self.o.push(S::St(p, v, 8)) } else { let v = ld(self.ea(i)?, 8); self.o.push(S::Set(dl, v)) } return Some(()) }
            M::Pextrb | M::Pextrw | M::Pextrd | M::Pextrq => { let n = match m { M::Pextrb => 1u8, M::Pextrw => 2, M::Pextrd => 4, _ => 8 }; let j = (i.immediate(2) as u32 & (16 / n as u32 - 1)) * n as u32; let g = i.op1_register().number() as u32; let v = part(r(if j >= 8 { xh(g) } else { xl(g) }), (j % 8) as u64 * 8, n); if store { let p = self.ea(i)?; self.o.push(S::St(p, v, n)) } else { self.set_reg(d, v)? } return Some(()) }
            M::Stmxcsr => return self.put(i, 0, k(0x1f80)), M::Ldmxcsr => return Some(()),
            _ => {}
        }
        if store { return None }
        // From a general register or a float in memory.
        if matches!(m, M::Cvtsi2sd | M::Cvtsi2ss) { let w = self.size(i, 1); let v = self.get(i, 1)?; let n = if m == M::Cvtsi2sd { 8 } else { 4 }; self.o.push(S::Set(dl, low(n, un(U::SF(n), w, v)))); return Some(()) }
        if matches!(m, M::Pinsrb | M::Pinsrw | M::Pinsrd | M::Pinsrq) { let n = match m { M::Pinsrb => 1u8, M::Pinsrw => 2, M::Pinsrd => 4, _ => 8 }; let j = (imm & (16 / n as u32 - 1)) * n as u32; let v = self.get(i, 1)?; let g = if j >= 8 { dh } else { dl }; let s = (j % 8) as u64 * 8; self.o.push(S::Set(g, if n == 8 { v } else { bi(B::Or, 8, bi(B::And, 8, r(g), k(!(mask(n) << s))), bi(B::Shl, 8, un(U::Zx, n, v), k(s))) })); return Some(()) }
        let shift = |m: M| Some(match m { M::Psllw => (Vf::ShlI, 2u8), M::Pslld => (Vf::ShlI, 4), M::Psllq => (Vf::ShlI, 8), M::Psrlw => (Vf::ShrI(false), 2), M::Psrld => (Vf::ShrI(false), 4), M::Psrlq => (Vf::ShrI(false), 8), M::Psraw => (Vf::ShrI(true), 2), M::Psrad => (Vf::ShrI(true), 4), _ => return None });
        if let Some((op, w)) = shift(m) { if i.op1_kind() != OpKind::Immediate8 {
            // By an amount in the low half of another register.
            let (n, _) = self.src(i, 1)?; self.o.push(S::Set(TMP + 6, n)); let top = w as u64 * 8; let n = r(TMP + 6); let out = bi(B::LtU, 8, n.clone(), k(top));
            let sar = op == Vf::ShrI(true); let o = if op == Vf::ShlI { B::Shl } else if sar { B::Sar } else { B::Shr }; let n = if sar { E::Sel(Box::new(out.clone()), Box::new(n), Box::new(k(top - 1))) } else { n };
            for g in [dl, dh] { let one = |j: u64| { let a = un(U::Zx, w, bi(B::Shr, 8, r(g), k(j * top))); let a = if sar { un(U::Sx, w, a) } else { a }; bi(B::Shl, 8, un(U::Zx, w, bi(o, 8, a, n.clone())), k(j * top)) }; let mut e = one(0); for j in 1..64 / top { e = bi(B::Or, 8, e, one(j)) } if !sar { e = E::Sel(Box::new(out.clone()), Box::new(e), Box::new(k(0))) } self.o.push(S::Set(g, e)) }
            return Some(()) } let c = i.immediate(1); let top = w as u64 * 8; if c >= top && op != Vf::ShrI(true) { self.o.push(S::Set(dl, k(0))); self.o.push(S::Set(dh, k(0))); return Some(()) } self.o.push(S::Vec(Box::new(Vo { op, w, n: 16, d: dn as Reg, a: dn as Reg, b: Reg::MAX, imm: c.min(if op == Vf::ShrI(true) { top - 1 } else { top }) }))); return Some(()) }
        if matches!(m, M::Pslldq | M::Psrldq) { let c = i.immediate(1) as u32; if c == 8 { if m == M::Psrldq { self.o.push(S::Set(dl, r(dh))); self.o.push(S::Set(dh, k(0))) } else { self.o.push(S::Set(dh, r(dl))); self.o.push(S::Set(dl, k(0))) } return Some(()) } let (a, b) = (r(dl), r(dh)); let s = (c % 8) as u64 * 8; let (lo, hi) = if c > 15 { (k(0), k(0)) } else if m == M::Psrldq { if c < 8 { (bi(B::Or, 8, bi(B::Shr, 8, a, k(s)), if s == 0 { k(0) } else { bi(B::Shl, 8, b.clone(), k(64 - s)) }), bi(B::Shr, 8, b, k(s))) } else { (bi(B::Shr, 8, b, k(s)), k(0)) } } else if c < 8 { (bi(B::Shl, 8, a.clone(), k(s)), bi(B::Or, 8, bi(B::Shl, 8, b, k(s)), if s == 0 { k(0) } else { bi(B::Shr, 8, a, k(64 - s)) })) } else { (k(0), bi(B::Shl, 8, a, k(s))) }; set2(self, lo, hi); return Some(()) }
        // Same register twice: all zeros, or all ones.
        if matches!(m, M::Pxor | M::Xorps | M::Xorpd | M::Psubd | M::Psubb | M::Psubq | M::Psubw) && i.op1_kind() == OpKind::Register && i.op1_register() == d { self.o.push(S::Set(dl, k(0))); self.o.push(S::Set(dh, k(0))); return Some(()) }
        if matches!(m, M::Pcmpeqd | M::Pcmpeqb | M::Pcmpeqw) && i.op1_kind() == OpKind::Register && i.op1_register() == d { self.o.push(S::Set(dl, k(u64::MAX))); self.o.push(S::Set(dh, k(u64::MAX))); return Some(()) }
        let (bl, bh) = self.src(i, 1)?;
        let halves = |l: &mut Self, f: &dyn Fn(E, E) -> E| { l.o.push(S::Set(TMP + 5, f(r(dl), bl.clone()))); l.o.push(S::Set(dh, f(r(dh), bh.clone()))); l.o.push(S::Set(dl, r(TMP + 5))) };
        // Element by element.
        use Vf::*;
        let lanes = Some(match m {
            M::Paddb => (Add, 1u8), M::Paddw => (Add, 2), M::Paddd => (Add, 4), M::Paddq => (Add, 8), M::Psubb => (Sub, 1), M::Psubw => (Sub, 2), M::Psubd => (Sub, 4), M::Psubq => (Sub, 8), M::Pmullw => (Mul, 2), M::Pmulld => (Mul, 4),
            M::Paddusb => (QAdd(false), 1), M::Paddusw => (QAdd(false), 2), M::Psubusb => (QSub(false), 1), M::Psubusw => (QSub(false), 2), M::Paddsb => (QAdd(true), 1), M::Paddsw => (QAdd(true), 2), M::Psubsb => (QSub(true), 1), M::Psubsw => (QSub(true), 2),
            M::Pcmpeqb => (Eq, 1), M::Pcmpeqw => (Eq, 2), M::Pcmpeqd => (Eq, 4), M::Pcmpeqq => (Eq, 8), M::Pcmpgtb => (Gt(true), 1), M::Pcmpgtw => (Gt(true), 2), M::Pcmpgtd => (Gt(true), 4), M::Pcmpgtq => (Gt(true), 8),
            M::Pmaxub => (Max(false), 1), M::Pminub => (Min(false), 1), M::Pmaxuw => (Max(false), 2), M::Pminuw => (Min(false), 2), M::Pmaxud => (Max(false), 4), M::Pminud => (Min(false), 4), M::Pmaxsb => (Max(true), 1), M::Pminsb => (Min(true), 1), M::Pmaxsw => (Max(true), 2), M::Pminsw => (Min(true), 2), M::Pmaxsd => (Max(true), 4), M::Pminsd => (Min(true), 4),
            M::Pavgb => (RHAdd(false), 1), M::Pavgw => (RHAdd(false), 2), M::Addps => (FAdd, 4), M::Addpd => (FAdd, 8), M::Subps => (FSub, 4), M::Subpd => (FSub, 8), M::Mulps => (FMul, 4), M::Mulpd => (FMul, 8), M::Divps => (FDiv, 4), M::Divpd => (FDiv, 8),
            _ => (And, 0),
        }).filter(|x| x.1 != 0);
        if let Some((op, w)) = lanes {
            let b = if i.op1_kind() == OpKind::Register { i.op1_register().number() as Reg } else { self.o.push(S::Set(FP + 31, bl)); self.o.push(S::Set(FP + HI + 31, bh)); 31 };
            self.o.push(S::Vec(Box::new(Vo { op, w, n: 16, d: dn as Reg, a: dn as Reg, b, imm: 0 }))); return Some(());
        }
        // The larger or smaller of each pair, one by one: these have an answer of their own for zeros and for numbers that are none.
        if let Some((op, w)) = match m { M::Maxpd => Some((B::FMaxX, 8u8)), M::Minpd => Some((B::FMinX, 8)), M::Maxps => Some((B::FMaxX, 4)), M::Minps => Some((B::FMinX, 4)), _ => None } {
            let d = dn as Reg; self.o.push(S::Set(FP + 30, bl)); self.o.push(S::Set(FP + HI + 30, bh));
            for h in [0, HI] { let (x, y) = (r(FP + h + d), r(FP + h + 30)); let e = if w == 8 { bi(op, 8, x, y) } else { let up = |e: E| bi(B::Shr, 8, e, k(32)); bi(B::Or, 8, un(U::Zx, 4, bi(op, 4, un(U::Zx, 4, x.clone()), un(U::Zx, 4, y.clone()))), bi(B::Shl, 8, un(U::Zx, 4, bi(op, 4, up(x), up(y))), k(32))) }; self.o.push(S::Set(FP + h + d, e)) }
            return Some(());
        }
        let one = |m: M| Some(match m { M::Pabsb => (Abs, 1u8), M::Pabsw => (Abs, 2), M::Pabsd => (Abs, 4), M::Sqrtps => (FSqrt, 4), M::Sqrtpd => (FSqrt, 8), M::Cvtdq2ps => (CvtSF, 4), _ => return None });
        if let Some((op, w)) = one(m) { let b = if i.op1_kind() == OpKind::Register { i.op1_register().number() as Reg } else { self.o.push(S::Set(FP + 31, bl)); self.o.push(S::Set(FP + HI + 31, bh)); 31 }; self.o.push(S::Vec(Box::new(Vo { op, w, n: 16, d: dn as Reg, a: b, b: Reg::MAX, imm: 0 }))); return Some(()) }
        // One scalar float.
        let fl2 = |m: M| Some(match m { M::Addsd => (B::FAdd, 8u8), M::Subsd => (B::FSub, 8), M::Mulsd => (B::FMul, 8), M::Divsd => (B::FDiv, 8), M::Minsd => (B::FMinX, 8), M::Maxsd => (B::FMaxX, 8), M::Addss => (B::FAdd, 4), M::Subss => (B::FSub, 4), M::Mulss => (B::FMul, 4), M::Divss => (B::FDiv, 4), M::Minss => (B::FMinX, 4), M::Maxss => (B::FMaxX, 4), _ => return None });
        if let Some((op, n)) = fl2(m) { self.o.push(S::Set(dl, low(n, bi(op, n, r(dl), bl)))); return Some(()) }
        let test = |n: u8, a: E, b: E| { let e = match imm & 3 { 0 => bi(B::FEq, n, a, b), 1 => bi(B::FLt, n, a, b), 2 => bi(B::FLe, n, a, b), _ => bi(B::FUno, n, a, b) }; let e = if imm & 4 != 0 { bi(B::Eq, 8, e, k(0)) } else { e }; un(U::Neg, n, e) };
        let round = |n: u8, e: E| un(match imm & 3 { 0 => U::FNear, 1 => U::FFloor, 2 => U::FCeil, _ => U::FTrunc }, n, e);
        // Interleave: `h` picks the upper halves.
        let mix = |a: E, b: E, w: u8, up: bool| { let per = 4 / w as u64; let bitsn = w as u64 * 8; let base = if up { 32 } else { 0 }; (0..per).fold(k(0), |e, j| bi(B::Or, 8, e, bi(B::Or, 8, bi(B::Shl, 8, part(a.clone(), base + j * bitsn, w), k(j * 2 * bitsn)), bi(B::Shl, 8, part(b.clone(), base + j * bitsn, w), k((j * 2 + 1) * bitsn))))) };
        let pick = |a: &(E, E), j: u32| part(if j >= 2 { a.1.clone() } else { a.0.clone() }, (j & 1) as u64 * 32, 4);
        let two = |a: E, b: E| bi(B::Or, 8, a, bi(B::Shl, 8, b, k(32)));
        let toint = |l: &mut Self, w: u8, near: bool| { let g = d.size() as u8; let e = if near { un(U::FNear, w, bl.clone()) } else { bl.clone() }; l.set_reg(d, un(U::FX(g), w, e)) };
        match m {
            M::Pxor | M::Xorps | M::Xorpd => halves(self, &|a, b| bi(B::Xor, 8, a, b)), M::Por | M::Orps | M::Orpd => halves(self, &|a, b| bi(B::Or, 8, a, b)), M::Pand | M::Andps | M::Andpd => halves(self, &|a, b| bi(B::And, 8, a, b)), M::Pandn | M::Andnps | M::Andnpd => halves(self, &|a, b| bi(B::And, 8, un(U::Not, 8, a), b)),
            M::Pmuludq => halves(self, &|a, b| bi(B::Mul, 8, un(U::Zx, 4, a), un(U::Zx, 4, b))), M::Pmuldq => halves(self, &|a, b| bi(B::Mul, 8, un(U::Sx, 4, a), un(U::Sx, 4, b))),
            M::Pmaddwd => halves(self, &|a, b| { let p = |s: u64| { let q = |o: u64| bi(B::Mul, 4, un(U::Sx, 2, bi(B::Shr, 8, a.clone(), k(s + o))), un(U::Sx, 2, bi(B::Shr, 8, b.clone(), k(s + o)))); bi(B::Add, 4, q(0), q(16)) }; two(p(0), p(32)) }),
            M::Pmulhuw | M::Pmulhw => halves(self, &|a, b| (0..4).fold(k(0), |e, j| bi(B::Or, 8, e, bi(B::Shl, 8, bi(if m == M::Pmulhw { B::MulHS } else { B::MulHU }, 2, bi(B::Shr, 8, a.clone(), k(j * 16)), bi(B::Shr, 8, b.clone(), k(j * 16))), k(j * 16))))),
            M::Punpcklqdq | M::Unpcklpd | M::Movlhps => self.o.push(S::Set(dh, bl)), M::Punpckhqdq | M::Unpckhpd => { self.o.push(S::Set(dl, r(dh))); let v = if i.op1_kind() == OpKind::Register && i.op1_register() == d { r(dh) } else { bh }; self.o.push(S::Set(dh, v)) } M::Movhlps => self.o.push(S::Set(dl, bh)), M::Movddup => { self.o.push(S::Set(TMP + 5, bl)); self.o.push(S::Set(dl, r(TMP + 5))); self.o.push(S::Set(dh, r(TMP + 5))) }
            M::Punpcklbw | M::Punpcklwd | M::Punpckldq | M::Unpcklps => { let w = match m { M::Punpcklbw => 1, M::Punpcklwd => 2, _ => 4 }; let a = r(dl); let (p, q) = (mix(a.clone(), bl.clone(), w, false), mix(a, bl, w, true)); set2(self, p, q) }
            M::Punpckhbw | M::Punpckhwd | M::Punpckhdq | M::Unpckhps => { let w = match m { M::Punpckhbw => 1, M::Punpckhwd => 2, _ => 4 }; let a = r(dh); let (p, q) = (mix(a.clone(), bh.clone(), w, false), mix(a, bh, w, true)); set2(self, p, q) }
            M::Pshufd => { let b = (bl, bh); let (p, q) = (two(pick(&b, imm & 3), pick(&b, imm >> 2 & 3)), two(pick(&b, imm >> 4 & 3), pick(&b, imm >> 6 & 3))); set2(self, p, q) }
            M::Shufps => { let (a, b) = ((r(dl), r(dh)), (bl, bh)); let (p, q) = (two(pick(&a, imm & 3), pick(&a, imm >> 2 & 3)), two(pick(&b, imm >> 4 & 3), pick(&b, imm >> 6 & 3))); set2(self, p, q) }
            M::Shufpd => { let p = if imm & 1 != 0 { r(dh) } else { r(dl) }; let q = if imm & 2 != 0 { bh } else { bl }; set2(self, p, q) }
            M::Pshuflw | M::Pshufhw => { let s = |v: E| (0..4).fold(k(0), |e, j| bi(B::Or, 8, e, bi(B::Shl, 8, part(v.clone(), ((imm >> (j * 2) & 3) * 16) as u64, 2), k(j as u64 * 16)))); let (p, q) = if m == M::Pshuflw { (s(bl), bh) } else { (bl, s(bh)) }; set2(self, p, q) }
            M::Pmovmskb => { let g = |v: E, s: u64| (0..8).fold(k(0), |e, j| bi(B::Or, 4, e, bi(B::Shl, 4, bi(B::And, 4, bi(B::Shr, 8, v.clone(), k(j * 8 + 7)), k(1)), k(j + s)))); let e = E::Name("sign_bits".into(), vec![bl, bh]); let _ = g; self.set_reg(d, e)? }
            M::Movmskpd => self.set_reg(d, bi(B::Or, 4, bi(B::Shr, 8, bl, k(63)), bi(B::Shl, 4, bi(B::Shr, 8, bh, k(63)), k(1))))?,
            M::Movmskps => self.set_reg(d, (0..4).fold(k(0), |e, j| bi(B::Or, 4, e, bi(B::Shl, 4, bi(B::And, 4, bi(B::Shr, 8, if j >= 2 { bh.clone() } else { bl.clone() }, k((j & 1) * 32 + 31)), k(1)), k(j)))))?,
            M::Pmovzxbw | M::Pmovzxbd | M::Pmovzxbq | M::Pmovzxwd | M::Pmovzxwq | M::Pmovzxdq | M::Pmovsxbw | M::Pmovsxbd | M::Pmovsxbq | M::Pmovsxwd | M::Pmovsxwq | M::Pmovsxdq => {
                let (from, to, sg) = match m { M::Pmovzxbw => (1u8, 2u8, false), M::Pmovzxbd => (1, 4, false), M::Pmovzxbq => (1, 8, false), M::Pmovzxwd => (2, 4, false), M::Pmovzxwq => (2, 8, false), M::Pmovzxdq => (4, 8, false), M::Pmovsxbw => (1, 2, true), M::Pmovsxbd => (1, 4, true), M::Pmovsxbq => (1, 8, true), M::Pmovsxwd => (2, 4, true), M::Pmovsxwq => (2, 8, true), _ => (4, 8, true) };
                let per = 8 / to as u64; let g = |h: u64| (0..per).fold(k(0), |e, j| { let v = bi(B::Shr, 8, bl.clone(), k((h * per + j) * from as u64 * 8)); let v = if sg { un(U::Zx, to, un(U::Sx, from, v)) } else { un(U::Zx, from, v) }; bi(B::Or, 8, e, bi(B::Shl, 8, v, k(j * to as u64 * 8))) }); let (p, q) = (g(0), g(1)); set2(self, p, q)
            }
            M::Sqrtsd => self.o.push(S::Set(dl, un(U::FSqrt, 8, bl))), M::Sqrtss => self.o.push(S::Set(dl, low(4, un(U::FSqrt, 4, bl)))),
            M::Comisd | M::Ucomisd => { let a = r(dl); self.fl(Fo::FCmp, 8, a, bl, k(0)) } M::Comiss | M::Ucomiss => { let a = r(dl); self.fl(Fo::FCmp, 4, a, bl, k(0)) }
            M::Cmpsd => self.o.push(S::Set(dl, test(8, r(dl), bl))), M::Cmpss => self.o.push(S::Set(dl, low(4, test(4, r(dl), bl)))), M::Cmppd => halves(self, &|a, b| test(8, a, b)),
            M::Cmpps => halves(self, &|a, b| two(test(4, a.clone(), b.clone()), test(4, bi(B::Shr, 8, a, k(32)), bi(B::Shr, 8, b, k(32))))),
            M::Cvttsd2si => toint(self, 8, false)?, M::Cvtsd2si => toint(self, 8, true)?, M::Cvttss2si => toint(self, 4, false)?, M::Cvtss2si => toint(self, 4, true)?,
            M::Cvtss2sd => self.o.push(S::Set(dl, un(U::FF(8), 4, bl))), M::Cvtsd2ss => self.o.push(S::Set(dl, low(4, un(U::FF(4), 8, bl)))),
            M::Cvtdq2pd => { let (p, q) = (un(U::SF(8), 4, bl.clone()), un(U::SF(8), 4, bi(B::Shr, 8, bl, k(32)))); set2(self, p, q) } M::Cvtps2pd => { let (p, q) = (un(U::FF(8), 4, bl.clone()), un(U::FF(8), 4, bi(B::Shr, 8, bl, k(32)))); set2(self, p, q) } M::Cvtpd2ps => { let p = two(un(U::FF(4), 8, bl), un(U::FF(4), 8, bh)); set2(self, p, k(0)) }
            M::Cvttps2dq | M::Cvtps2dq => { let c = |e: E| un(U::FX(4), 4, if m == M::Cvtps2dq { un(U::FNear, 4, e) } else { e }); let g = |h: E| two(c(h.clone()), c(bi(B::Shr, 8, h, k(32)))); let (p, q) = (g(bl), g(bh)); set2(self, p, q) } M::Cvttpd2dq => { let p = two(un(U::FX(4), 8, bl), un(U::FX(4), 8, bh)); set2(self, p, k(0)) }
            M::Roundsd => self.o.push(S::Set(dl, round(8, bl))), M::Roundss => self.o.push(S::Set(dl, low(4, round(4, bl)))),
            M::Packuswb | M::Packsswb | M::Packssdw | M::Packusdw => { let (n, name) = match m { M::Packuswb => (1u8, "pack_su8"), M::Packsswb => (1, "pack_ss8"), M::Packssdw => (2, "pack_ss16"), _ => (2, "pack_su16") }; let _ = n; let (p, q) = (E::Name(name.into(), vec![r(dl), r(dh)]), E::Name(name.into(), vec![bl, bh])); set2(self, p, q) }
            M::Pshufb => { let (p, q) = (E::Name("pick8".into(), vec![r(dl), r(dh), bl]), E::Name("pick8".into(), vec![r(dl), r(dh), bh])); set2(self, p, q) }
            M::Palignr => { let c = imm.min(32); let g = [bl, bh, r(dl), r(dh), k(0), k(0)]; let at = |h: usize| { let j = (c / 8) as usize + h; let s = (c % 8) as u64 * 8; let a = g.get(j).cloned().unwrap_or(k(0)); let b = g.get(j + 1).cloned().unwrap_or(k(0)); if s == 0 { a } else { bi(B::Or, 8, bi(B::Shr, 8, a, k(s)), bi(B::Shl, 8, b, k(64 - s))) } }; let (p, q) = (at(0), at(1)); set2(self, p, q) }
            M::Psadbw => halves(self, &|a, b| E::Name("sum_abs_diff8".into(), vec![a, b])),
            M::Ptest => { let (a, b) = ((r(dl), r(dh)), (bl, bh)); let zf = bi(B::Eq, 8, bi(B::Or, 8, bi(B::And, 8, a.0.clone(), b.0.clone()), bi(B::And, 8, a.1.clone(), b.1.clone())), k(0)); let cf = bi(B::Eq, 8, bi(B::Or, 8, bi(B::And, 8, un(U::Not, 8, a.0), b.0), bi(B::And, 8, un(U::Not, 8, a.1), b.1)), k(0)); self.fl(Fo::Bits, 1, bi(B::Or, 1, bi(B::Shl, 1, zf, k(2)), bi(B::Shl, 1, cf, k(1))), k(0), k(0)) }
            _ => return None,
        }
        Some(())
    }

    // The old floating-point unit ---------------------------------------------------------------------
    /// Its eight registers form a stack. Each value moves down a place on a push and up on a pop, so the
    /// top is always the same name; the copies vanish later. Values are kept as doubles, not in 80 bits.
    fn x87(&mut self, i: &Instruction) -> Option<()> {
        let m = i.mnemonic(); let st = |n: u32| r(ST + n as Reg);
        let push = |l: &mut Self, v: E| { l.o.push(S::Set(TMP + 5, v)); for n in (1..8).rev() { l.o.push(S::Set(ST + n, r(ST + n - 1))) } l.o.push(S::Set(ST, r(TMP + 5))) };
        let pop = |l: &mut Self| for n in 0..7 { l.o.push(S::Set(ST + n, r(ST + n + 1))) };
        let mem = i.op_count() > 0 && (0..i.op_count()).any(|n| i.op_kind(n) == OpKind::Memory); let w = if mem { i.memory_size().size() as u8 } else { 0 };
        let at = |n: u32| i.op_register(n).number() as u32;
        let name = format!("{m:?}");
        let whole = |l: &Self| -> Option<E> { let a = l.ea(i)?; Some(match w { 8 => un(U::SF(8), 8, ld(a, 8)), 4 => un(U::SF(8), 4, ld(a, 4)), _ => un(U::SF(8), 4, un(U::Sx, 2, ld(a, 2))) }) };
        let float = |l: &mut Self| -> Option<E> { let a = l.ea(i)?; Some(match w { 4 => un(U::FF(8), 4, ld(a, 4)), 8 => ld(a, 8), 10 => {
            let a = l.hold(4, a); let (f, e) = (l.hold(6, ld(a.clone(), 8)), l.hold(7, ld(bi(B::Add, l.z, a, k(8)), 2)));
            let x = bi(B::And, 4, un(U::Zx, 2, e.clone()), k(0x7fff)); let sign = bi(B::Shl, 8, bi(B::Shr, 4, un(U::Zx, 2, e), k(15)), k(63));
            let ex = E::Sel(Box::new(bi(B::Eq, 4, x.clone(), k(0x7fff))), Box::new(k(0x7ff)), Box::new(bi(B::Sub, 4, x.clone(), k(15360))));
            bi(B::Or, 8, sign, E::Sel(Box::new(bi(B::Eq, 4, x, k(0))), Box::new(k(0)), Box::new(bi(B::Or, 8, bi(B::Shl, 8, un(U::Zx, 4, ex), k(52)), bi(B::And, 8, bi(B::Shr, 8, f, k(11)), k((1 << 52) - 1))))))
        } _ => return None }) };
        // To a whole number, the way the control word says to round.
        let round = |v: E, f: &dyn Fn(E) -> E| { let rc = bi(B::And, 4, r(CW), k(0xc00)); let is = |n: u64| Box::new(bi(B::Eq, 4, rc.clone(), k(n))); E::Sel(is(0xc00), Box::new(f(un(U::FTrunc, 8, v.clone()))), Box::new(E::Sel(is(0), Box::new(f(un(U::FNear, 8, v.clone()))), Box::new(E::Sel(is(0x400), Box::new(f(un(U::FFloor, 8, v.clone()))), Box::new(f(un(U::FCeil, 8, v)))))))) };
        let status = |l: &mut Self, a: E, b: E| { let (lt, u, eq) = (bi(B::FLt, 8, a.clone(), b.clone()), bi(B::FUno, 8, a.clone(), b.clone()), bi(B::FEq, 8, a, b)); l.o.push(S::Set(SW, bi(B::Or, 4, bi(B::Or, 4, bi(B::Shl, 4, bi(B::Or, 4, u.clone(), lt), k(8)), bi(B::Shl, 4, u.clone(), k(10))), bi(B::Shl, 4, bi(B::Or, 4, u, eq), k(14))))) };
        match m {
            M::Wait | M::Fnop | M::Fnclex | M::Fclex | M::Ffree | M::Femms => {}
            M::Fninit | M::Finit => self.o.push(S::Set(CW, k(0x37f))),
            M::Sahf => { let a = bi(B::And, 4, bi(B::Shr, 4, r(0), k(8)), k(0xff)); self.fl(Fo::Ah, 4, a, k(0), k(0)) }
            M::Fld => { let v = if mem { float(self)? } else { st(at(0)) }; push(self, v) }
            M::Fild => { let v = whole(self)?; push(self, v) }
            M::Fld1 => push(self, k(1f64.to_bits())), M::Fldz => push(self, k(0)), M::Fldpi => push(self, k(std::f64::consts::PI.to_bits())), M::Fldl2e => push(self, k(std::f64::consts::LOG2_E.to_bits())), M::Fldl2t => push(self, k(std::f64::consts::LOG2_10.to_bits())), M::Fldln2 => push(self, k(std::f64::consts::LN_2.to_bits())), M::Fldlg2 => push(self, k(std::f64::consts::LOG10_2.to_bits())),
            M::Fst | M::Fstp => {
                if mem { let a = self.ea(i)?; match w { 4 => self.o.push(S::St(a, un(U::FF(4), 8, st(0)), 4)), 8 => self.o.push(S::St(a, st(0), 8)), 10 => {
                    let a = self.hold(4, a); let e = bi(B::And, 4, un(U::Zx, 4, bi(B::Shr, 8, st(0), k(52))), k(0x7ff)); let sign = bi(B::Shl, 4, un(U::Zx, 4, bi(B::Shr, 8, st(0), k(63))), k(15));
                    let ex = E::Sel(Box::new(bi(B::Eq, 4, e.clone(), k(0))), Box::new(k(0)), Box::new(E::Sel(Box::new(bi(B::Eq, 4, e.clone(), k(0x7ff))), Box::new(k(0x7fff)), Box::new(bi(B::Add, 4, e.clone(), k(15360))))));
                    self.o.push(S::St(a.clone(), bi(B::Or, 8, bi(B::Shl, 8, st(0), k(11)), bi(B::Shl, 8, un(U::Zx, 4, bi(B::Ne, 4, e, k(0))), k(63))), 8)); self.o.push(S::St(bi(B::Add, self.z, a, k(8)), bi(B::Or, 4, sign, ex), 2))
                } _ => return None } } else { self.o.push(S::Set(ST + at(0) as Reg, st(0))) }
                if m == M::Fstp { pop(self) }
            }
            M::Fist | M::Fistp | M::Fisttp => { let a = self.ea(i)?; let n = if w == 2 { 4 } else { w }; let f = |v: E| un(U::FX(n), 8, v); let v = if m == M::Fisttp { f(st(0)) } else { round(st(0), &f) }; self.o.push(S::St(a, v, w)); if m != M::Fist { pop(self) } }
            M::Fxch => { let n = if i.op_count() > 1 { at(1) } else { at(0) }; self.o.push(S::Set(TMP + 5, st(0))); self.o.push(S::Set(ST, st(n))); self.o.push(S::Set(ST + n as Reg, r(TMP + 5))) }
            M::Fchs => self.o.push(S::Set(ST, un(U::FNeg, 8, st(0)))), M::Fabs => self.o.push(S::Set(ST, un(U::FAbs, 8, st(0)))), M::Fsqrt => self.o.push(S::Set(ST, un(U::FSqrt, 8, st(0)))), M::Frndint => { let v = round(st(0), &|v| v); self.o.push(S::Set(ST, v)) }
            M::Fnstcw | M::Fstcw => { let a = self.ea(i)?; self.o.push(S::St(a, r(CW), 2)) }
            M::Fldcw => { let a = self.ea(i)?; self.o.push(S::Set(CW, un(U::Zx, 2, ld(a, 2)))) }
            M::Fnstsw | M::Fstsw => self.put(i, 0, r(SW))?,
            M::Ftst => status(self, st(0), k(0)), M::Fxam => return None,
            M::Fcom | M::Fcomp | M::Fcompp | M::Fucom | M::Fucomp | M::Fucompp | M::Ficom | M::Ficomp => {
                let b = if name.starts_with("Fi") { whole(self)? } else if mem { float(self)? } else if name.ends_with("pp") { st(1) } else { st(if i.op_count() > 1 { at(1) } else { at(0) }) }; let b = self.hold(5, b); status(self, st(0), b);
                if name.ends_with("pp") { pop(self); pop(self) } else if name.ends_with('p') { pop(self) }
            }
            M::Fcomi | M::Fcomip | M::Fucomi | M::Fucomip => { let n = if i.op_count() > 1 { at(1) } else { at(0) }; self.fl(Fo::FCmp, 8, st(0), st(n), k(0)); if name.ends_with("ip") { pop(self) } }
            M::Fcmovb | M::Fcmovnb | M::Fcmove | M::Fcmovne | M::Fcmovbe | M::Fcmovnbe | M::Fcmovu | M::Fcmovnu => { let c = E::Cc(match m { M::Fcmovb => C::B, M::Fcmovnb => C::Ae, M::Fcmove => C::Z, M::Fcmovne => C::Nz, M::Fcmovbe => C::Be, M::Fcmovnbe => C::A, M::Fcmovu => C::P, _ => C::Np }, 0); let n = if i.op_count() > 1 { at(1) } else { at(0) }; self.o.push(S::Set(ST, E::Sel(Box::new(c), Box::new(st(n)), Box::new(st(0))))) }
            M::Fsin | M::Fcos | M::Fpatan | M::Fptan | M::Fyl2x | M::F2xm1 | M::Fscale | M::Fprem | M::Fyl2xp1 | M::Fsincos => {
                let f = |n: &str, v: Vec<E>| E::Name(n.into(), v);
                match m {
                    M::Fsin => self.o.push(S::Set(ST, f("sin", vec![st(0)]))), M::Fcos => self.o.push(S::Set(ST, f("cos", vec![st(0)]))),
                    M::Fsincos => { self.o.push(S::Set(TMP + 7, f("cos", vec![st(0)]))); self.o.push(S::Set(ST, f("sin", vec![st(0)]))); push(self, r(TMP + 7)) }
                    M::Fptan => { self.o.push(S::Set(ST, f("tan", vec![st(0)]))); push(self, k(1f64.to_bits())) }
                    M::Fpatan => { self.o.push(S::Set(ST + 1, f("atan2", vec![st(1), st(0)]))); pop(self) }
                    M::Fyl2x => { self.o.push(S::Set(ST + 1, bi(B::FMul, 8, st(1), f("log2", vec![st(0)])))); pop(self) }
                    M::Fyl2xp1 => { self.o.push(S::Set(ST + 1, bi(B::FMul, 8, st(1), f("log2", vec![bi(B::FAdd, 8, st(0), k(1f64.to_bits()))])))); pop(self) }
                    M::F2xm1 => self.o.push(S::Set(ST, bi(B::FSub, 8, f("exp2", vec![st(0)]), k(1f64.to_bits())))),
                    M::Fscale => self.o.push(S::Set(ST, bi(B::FMul, 8, st(0), f("exp2", vec![un(U::FTrunc, 8, st(1))])))),
                    _ => { self.o.push(S::Set(ST, f("fmod", vec![st(0), st(1)]))); self.o.push(S::Set(SW, k(0))) }
                }
            }
            _ => {
                let core = name.trim_start_matches("Fi").trim_start_matches('F'); let popped = core.ends_with('p') && !mem; let core = if popped { &core[..core.len() - 1] } else { core };
                let (o, back) = match core { "add" => (B::FAdd, false), "sub" => (B::FSub, false), "subr" => (B::FSub, true), "mul" => (B::FMul, false), "div" => (B::FDiv, false), "divr" => (B::FDiv, true), _ => return None };
                let (d, v) = if mem { (0, if name.starts_with("Fi") { whole(self)? } else { float(self)? }) } else if i.op_count() > 1 { (at(0), st(at(1))) } else { (at(0), st(0)) };
                let e = if back { bi(o, 8, v, st(d)) } else { bi(o, 8, st(d), v) }; self.o.push(S::Set(ST + d as Reg, e)); if popped { pop(self) }
            }
        }
        Some(())
    }
}
