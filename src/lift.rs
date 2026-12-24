//! Turns one processor's instructions into the common language, a block at a time.
use crate::{a64, arm, mips, ppc, rv, x86, elf::{Arch, Elf}, ir::S};

/// One instruction (or an inseparable pair) in the common language.
pub struct Step { pub ip: u64, pub next: u64, pub code: Vec<S>, /** Control may leave here. */ pub end: bool, /** It may go two ways or more. */ pub fork: bool }

/// The instruction at `ip`; on ARM the lowest bit of `ip` means Thumb.
pub fn one(e: &Elf, ip: u64) -> Option<Step> { read(e, ip, false) }
/// `plain`: for reading rather than running; x86 calls and returns then leave the stack alone.
pub fn read(e: &Elf, ip: u64, plain: bool) -> Option<Step> {
    let mut code = vec![];
    let word = |a: u64| -> Option<u32> { let b: [u8; 4] = e.slice(a, a + 4)?.try_into().ok()?; Some(if e.be { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }) };
    let len = match e.arch {
        Arch::Arm64 => { a64::lift(word(ip)?, ip, &mut code); 4 }
        Arch::Riscv64 | Arch::Riscv32 => { let b = e.slice(ip, ip + 2).filter(|b| b.len() == 2)?; let h = u16::from_le_bytes([b[0], b[1]]) as u32; rv::lift(if h & 3 == 3 { word(ip)? } else { h }, ip, e.arch.ptr() as u8, &mut code) }
        Arch::Arm => { let a = ip & !1; arm::lift(a, ip & 1 != 0, &|o| { let b = e.slice(a + o, a + o + 2).filter(|b| b.len() == 2)?; Some(u16::from_le_bytes([b[0], b[1]]) as u32) }, &mut code)? }
        Arch::Mips => mips::lift(ip, e.be, &|o| word(ip.wrapping_add(o)), plain, &mut code)?,
        Arch::Ppc | Arch::Ppc64 => { ppc::lift(word(ip)?, ip, e.arch.ptr() as u8, e.be, &mut code); 4 }
        Arch::X64 | Arch::X86 => { let b = e.slice(ip, ip + 15).filter(|b| !b.is_empty())?; let z = e.arch.ptr() as u8; let i = iced_x86::Decoder::with_ip(z as u32 * 8, b, ip, iced_x86::DecoderOptions::NONE).decode(); if i.is_invalid() { return None } x86::lift(&i, z, plain, &mut code); i.len() as u64 }
    };
    // 32-bit x86 has no way to read its own address but a call: to the next instruction, or to a two-instruction helper.
    if plain && e.arch == Arch::X86 && let Some(S::Call(crate::ir::To::At(t))) = code.last() {
        use crate::ir::{E, B, r, k, bi}; let (t, next) = (*t, ip + len);
        if t == next { code.pop(); code.push(S::Set(4, bi(B::Sub, 4, r(4), k(4)))); code.push(S::St(r(4), E::K(next), 4)) }
        else if let Some([0x8b, m, 0x24, 0xc3]) = e.slice(t, t + 4) && m & 0xc7 == 4 { let q = (m >> 3 & 7) as u32; code.pop(); code.push(S::Set(q, E::K(next))) }
    }
    fn leaves(s: &S) -> (bool, bool) { match s { S::Jmp(crate::ir::To::At(_)) | S::Ret | S::Call(_) => (true, false), S::Jmp(_) | S::Br(..) => (true, true), S::If(_, v) => { let x = v.iter().fold((false, false), |a, s| { let b = leaves(s); (a.0 || b.0, a.1 || b.1) }); (x.0, x.0) } _ => (false, false) } }
    let (end, fork) = code.iter().fold((false, false), |a, s| { let b = leaves(s); (a.0 || b.0, a.1 || b.1) });
    Some(Step { ip, next: ip + len, code, end, fork })
}
pub fn block(e: &Elf, at: u64) -> Vec<Step> {
    let mut v = vec![];
    let mut ip = at;
    while v.len() < 200 && let Some(s) = one(e, ip) { ip = s.next; let end = s.end; v.push(s); if end { break } }
    v
}
