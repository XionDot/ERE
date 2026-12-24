//! Object files and kernel modules are programs the linker has not finished. This does the linker's
//! part in memory, giving every section an address and filling in the references, so the rest of ERE
//! sees an ordinary program.
use crate::elf::{Arch, Data, Elf, Fix, Parts, R, Seg, cstr, text, u16a, u32a, u64a};
use crate::fast::{HashMap};

pub fn link(data: Data, arch: Arch, mut p: Parts) -> R<Elf> {
    if !matches!(arch, Arch::X64 | Arch::Arm64) { return Err(format!("this is an unlinked object file for {}. ERE reads those for x86-64 and ARM64; link it into a program or library first", arch.name())) }
    let shoff = u64a(&data, 40)? as usize;
    let mut d = data.to_vec();
    let mut at = 0x1_0000u64;
    let mut base = vec![0u64; p.secs.len()];
    p.segs.clear();
    for i in 0..p.secs.len() {
        let flags = u64a(&d, shoff + i * 64 + 8)?;
        let align = u64a(&d, shoff + i * 64 + 48)?.clamp(16, 1 << 16).next_power_of_two();
        let s = &mut p.secs[i];
        if flags & 2 == 0 || s.len == 0 { continue }
        at = at.next_multiple_of(align);
        base[i] = at;
        s.va = at;
        p.segs.push(Seg { va: at, off: s.off, len: if s.kind == 8 { 0 } else { s.len }, mem: s.len as u64, exec: flags & 4 != 0 });
        at += s.len as u64 + 16;
    }
    let sy = p.secs.iter().find(|s| s.kind == 2).cloned().ok_or("this object file has no symbols")?;
    let st = p.secs.get(sy.link as usize).cloned().ok_or("this object file is damaged")?;
    let n = sy.len / 24;
    let (got, far) = (at.next_multiple_of(4096), at.next_multiple_of(4096) + (n as u64 + 1) * 8 + 4096);
    let mut addr = vec![0u64; n];
    let mut fix = vec![];
    for (k, a) in addr.iter_mut().enumerate() {
        let o = sy.off + k * 24;
        let (sh, v) = (u16a(&d, o + 6)? as usize, u64a(&d, o + 8)?);
        *a = if sh == 0 || sh == 0xfff2 { let a = far + k as u64 * 16; if k > 0 { fix.push((a, Fix::Import { name: text(cstr(&d, st.off + u32a(&d, o)? as usize)), add: 0, weak: false })) } a } else if sh < base.len() { base[sh] + v } else { v };
        if sh > 0 && sh < base.len() && base[sh] != 0 { d[o + 8..o + 16].copy_from_slice(&a.to_le_bytes()) }
    }
    let mut slots: HashMap<usize, u64> = HashMap::default();
    let mut left = 0;
    for i in 0..p.secs.len() {
        let s = p.secs[i].clone();
        if s.kind != 4 { continue }
        let target = u32a(&d, shoff + i * 64 + 44)? as usize;
        if target >= base.len() || base[target] == 0 { continue }
        for r in 0..s.len / 24 {
            let o = s.off + r * 24;
            let (off, ty, sym, add) = (u64a(&d, o)?, u32a(&d, o + 8)?, u32a(&d, o + 12)? as usize, u64a(&d, o + 16)?);
            let (q, pc) = (p.secs[target].off + off as usize, base[target] + off);
            let Some(&v) = addr.get(sym) else { continue };
            let mut slot = || { let k = slots.len() as u64; *slots.entry(sym).or_insert(got + k * 8) };
            let t = v.wrapping_add(add);
            if q + 8 > d.len() && q + 4 > d.len() { continue }
            let set32 = |d: &mut Vec<u8>, x: u64| d[q..q + 4].copy_from_slice(&(x as u32).to_le_bytes());
            if arch == Arch::X64 {
                match ty {
                    1 => { if q + 8 <= d.len() { d[q..q + 8].copy_from_slice(&t.to_le_bytes()) } fix.push((pc, if v >= far { Fix::Import { name: text(cstr(&d, st.off + u32a(&d, sy.off + sym * 24)? as usize)), add, weak: false } } else { Fix::Ptr(t) })) }
                    2 | 4 => set32(&mut d, t.wrapping_sub(pc)),
                    10 | 11 => set32(&mut d, t),
                    9 | 41 | 42 => { let s = slot(); set32(&mut d, s.wrapping_add(add).wrapping_sub(pc)) }
                    0 => {}
                    _ => left += 1,
                }
                continue;
            }
            let w = u32a(&d, q)?;
            let page = |t: u64, w: u32| { let i = (t >> 12).wrapping_sub(pc >> 12) as u32; w & 0x9f00_001f | (i & 3) << 29 | (i >> 2 & 0x7ffff) << 5 };
            let lo = |t: u64, s: u32| w & !0x003f_fc00 | ((t as u32 & 0xfff) >> s) << 10;
            let n = match ty {
                257 => { if q + 8 <= d.len() { d[q..q + 8].copy_from_slice(&t.to_le_bytes()) } fix.push((pc, if v >= far { Fix::Import { name: text(cstr(&d, st.off + u32a(&d, sy.off + sym * 24)? as usize)), add, weak: false } } else { Fix::Ptr(t) })); continue }
                258 => t as u32, 261 | 314 => t.wrapping_sub(pc) as u32,
                282 | 283 => w & 0xfc00_0000 | (t.wrapping_sub(pc) >> 2) as u32 & 0x03ff_ffff,
                275 | 276 => page(t, w), 277 | 278 => lo(t, 0), 284 => lo(t, 1), 285 => lo(t, 2), 286 => lo(t, 3), 299 => lo(t, 4),
                280 | 273 => w & !0x00ff_ffe0 | ((t.wrapping_sub(pc) >> 2) as u32 & 0x7ffff) << 5,
                279 => w & !0x0007_ffe0 | ((t.wrapping_sub(pc) >> 2) as u32 & 0x3fff) << 5,
                274 => { let i = t.wrapping_sub(pc) as u32; w & 0x9f00_001f | (i & 3) << 29 | (i >> 2 & 0x7ffff) << 5 }
                311 => page(slot(), w), 312 => lo(slot(), 3),
                0 => continue, _ => { left += 1; continue }
            };
            set32(&mut d, n as u64);
        }
    }
    // The table of addresses that code reaches through a pointer.
    let off = d.len();
    let mut s: Vec<(usize, u64)> = slots.into_iter().collect();
    s.sort_by_key(|x| x.1);
    for (sym, a) in &s { d.extend(addr[*sym].to_le_bytes()); fix.push((*a, if addr[*sym] >= far { Fix::Import { name: text(cstr(&d, st.off + u32a(&d, sy.off + sym * 24)? as usize)), add: 0, weak: false } } else { Fix::Ptr(addr[*sym]) })) }
    if !s.is_empty() { p.segs.push(Seg { va: got, off, len: s.len() * 8, mem: s.len() as u64 * 8, exec: false }) }
    p.fixups = fix;
    p.pie = true;
    p.listed = true;
    p.notes.push("an unlinked object file: addresses are ERE's own".into());
    if left > 0 { p.notes.push(format!("{left} references of unusual kinds were left unresolved")) }
    Elf::build(Data::Own(d), "ELF object", arch, p)
}
