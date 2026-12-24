//! x86-64 instruction length, nothing else. Used to walk from a function's start to the
//! instruction that holds a hit, so only that instruction needs a full decode.
//! `ere selftest` compares it with iced-x86 on every instruction of a binary.

// Per-opcode flags: M = ModRM, B = imm8, Z = imm16/32, X = needs the slow path.
const M: u8 = 1; const B: u8 = 2; const Z: u8 = 4; const X: u8 = 8;

const fn one() -> [u8; 256] {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 0x40 { t[i] = match i & 7 { 0..=3 => M, 4 => B, 5 => Z, _ => X }; i += 1 }
    while i < 0x50 { t[i] = X; i += 1 } // REX
    i = 0x60; while i < 0x68 { t[i] = X; i += 1 }
    t[0x63] = M; t[0x68] = Z; t[0x69] = M | Z; t[0x6a] = B; t[0x6b] = M | B;
    i = 0x70; while i < 0x80 { t[i] = B; i += 1 }
    t[0x80] = M | B; t[0x81] = M | Z; t[0x82] = X; t[0x83] = M | B;
    i = 0x84; while i < 0x90 { t[i] = M; i += 1 }
    t[0x8f] = X; t[0x9a] = X;
    i = 0xa0; while i < 0xa4 { t[i] = X; i += 1 }
    t[0xa8] = B; t[0xa9] = Z;
    i = 0xb0; while i < 0xb8 { t[i] = B; i += 1 }
    while i < 0xc0 { t[i] = X; i += 1 }
    t[0xc0] = M | B; t[0xc1] = M | B; t[0xc2] = X; t[0xc4] = X; t[0xc5] = X; t[0xc6] = M | B; t[0xc7] = M | Z;
    t[0xc8] = X; t[0xca] = X; t[0xcd] = B;
    i = 0xd0; while i < 0xd4 { t[i] = M; i += 1 }
    t[0xd4] = X; t[0xd5] = X; t[0xd6] = X;
    i = 0xd8; while i < 0xe0 { t[i] = M; i += 1 }
    while i < 0xe8 { t[i] = B; i += 1 }
    t[0xe8] = X; t[0xe9] = X; t[0xea] = X; t[0xeb] = B;
    t[0xf0] = X; t[0xf2] = X; t[0xf3] = X; t[0xf6] = X; t[0xf7] = X; t[0xfe] = M; t[0xff] = M;
    t[0x0f] = X;
    t
}
const fn two() -> [u8; 256] {
    let mut t = [M; 256];
    let none = [0x05, 0x06, 0x07, 0x08, 0x09, 0x0b, 0x0e, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x37, 0x77, 0xa0, 0xa1, 0xa2, 0xa8, 0xa9, 0xaa];
    let mut i = 0; while i < none.len() { t[none[i]] = 0; i += 1 }
    i = 0x80; while i < 0x90 { t[i] = X; i += 1 }
    i = 0xc8; while i < 0xd0 { t[i] = 0; i += 1 }
    let imm = [0x70, 0x71, 0x72, 0x73, 0xa4, 0xac, 0xba, 0xc2, 0xc4, 0xc5, 0xc6];
    i = 0; while i < imm.len() { t[imm[i]] = M | B; i += 1 }
    t
}
const ONE: [u8; 256] = one();
static ONE_T: [u8; 256] = ONE;
static TWO: [u8; 256] = two();

/// Bytes taken by ModRM, SIB and displacement at `p`.
#[inline(always)]
fn modrm(b: &[u8], p: usize) -> Option<usize> {
    let m = *b.get(p)?;
    let (md, rm) = (m >> 6, m & 7);
    if md == 3 { return Some(1) }
    let mut n = 1;
    if rm == 4 { n = 2; if md == 0 && *b.get(p + 1)? & 7 == 5 { return Some(6) } }
    else if rm == 5 && md == 0 { return Some(5) }
    Some(n + match md { 1 => 1, 2 => 4, _ => 0 })
}

/// Length of the instruction at the start of `b`, or None when it is not one this table knows.
/// The common shapes (no legacy prefix, one-byte opcode, no odd operand) take one table load each.
#[inline(always)]
pub fn len(b: &[u8]) -> Option<usize> {
    if let Some(w) = b.first_chunk::<8>() {
        let rex = (w[0] & 0xf0 == 0x40) as usize;
        let op = w[rex];
        let f = FAST[op as usize];
        if f != 0 {
            if f & 0x80 == 0 { return Some(rex + f as usize) }
            let m = w[rex + 1];
            let mut n = rex + (f & 0x7f) as usize + MOD[m as usize] as usize;
            if m & 0xc7 == 4 && w[rex + 2] & 7 == 5 { n += 4 }
            return Some(n).filter(|&n| n <= b.len());
        }
    }
    slow(b)
}
/// 0 = take the slow path; 0x80 | n = n bytes plus what ModRM adds; otherwise the whole length.
const fn fast() -> [u8; 256] {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        let f = ONE[i];
        // 66/67-prefixed forms never get here, so an imm16/32 is always 4 bytes.
        if f & X == 0 && !matches!(i, 0x26 | 0x2e | 0x36 | 0x3e | 0x64..=0x67) {
            let n = 1 + (f & B != 0) as u8 + if f & Z != 0 { 4 } else { 0 };
            t[i] = if f & M != 0 { 0x80 | (n + 1) } else { n };
        }
        i += 1;
    }
    t[0xe8] = 5; t[0xe9] = 5;
    t
}
const fn mods() -> [u8; 256] {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        let (md, rm) = (i >> 6, i & 7);
        t[i] = if md == 3 { 0 } else { (rm == 4) as u8 + match md { 1 => 1, 2 => 4, _ => if rm == 5 { 4 } else { 0 } } };
        i += 1;
    }
    t
}
static FAST: [u8; 256] = fast();
static MOD: [u8; 256] = mods();

fn slow(b: &[u8]) -> Option<usize> {
    let mut p = 0;
    let (mut o16, mut a32, mut w) = (false, false, false);
    loop {
        match *b.get(p)? { 0x66 => o16 = true, 0x67 => a32 = true, 0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 | 0xf0 | 0xf2 | 0xf3 => {} _ => break }
        p += 1;
    }
    let mut c = b[p];
    if c & 0xf0 == 0x40 { w = c & 8 != 0; p += 1; c = *b.get(p)? }
    p += 1;
    let iz = if o16 && !w { 2 } else { 4 };
    let f = ONE_T[c as usize];
    if f & X == 0 {
        if f & M != 0 { p += modrm(b, p)? }
        if f & B != 0 { p += 1 } else if f & Z != 0 { p += iz }
    } else {
        match c {
            0xe8 | 0xe9 => p += 4,
            0xb8..=0xbf => p += if w { 8 } else { iz },
            // XOP shares this byte with `pop r/m`; rare enough to leave to the full decoder.
            0x8f => { if *b.get(p)? & 0x1f >= 8 { return None } p += modrm(b, p)? }
            0xc2 | 0xca => p += 2,
            0xc8 => p += 3,
            0xa0..=0xa3 => p += if a32 { 4 } else { 8 },
            0xf6 => { let r = *b.get(p)? >> 3 & 7; p += modrm(b, p)? + if r < 2 { 1 } else { 0 } }
            0xf7 => { let r = *b.get(p)? >> 3 & 7; p += modrm(b, p)? + if r < 2 { iz } else { 0 } }
            0x0f => {
                let c = *b.get(p)?;
                p += 1;
                match c {
                    0x38 => { p += 1; p += modrm(b, p)? }
                    0x3a => { p += 1; p += modrm(b, p)? + 1 }
                    0x80..=0x8f => p += 4,
                    _ => { let f = TWO[c as usize]; if f & M != 0 { p += modrm(b, p)? } if f & B != 0 { p += 1 } }
                }
            }
            0xc5 => { let c = *b.get(p + 1)?; p += 2; p = vex(b, p, 1, c)? }
            0xc4 => { let (m, c) = (*b.get(p)? & 0x1f, *b.get(p + 2)?); p += 3; p = vex(b, p, m, c)? }
            0x62 => { let (m, c) = (*b.get(p)? & 7, *b.get(p + 3)?); p += 4; p = vex(b, p, m, c)? }
            _ => return None,
        }
    }
    (p <= b.len() && p <= 15).then_some(p)
}
fn vex(b: &[u8], p: usize, map: u8, op: u8) -> Option<usize> {
    if map == 1 && op == 0x77 { return Some(p) }
    let imm = match map { 1 => TWO[op as usize] & B != 0, 3 => true, 2 | 5 | 6 => false, _ => return None };
    Some(p + modrm(b, p)? + imm as usize)
}
