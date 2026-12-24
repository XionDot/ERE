//! Windows programs: .exe, .dll, .sys and .efi, 32 and 64-bit. Function bounds come from the
//! exception table, which the compiler writes exactly; 32-bit files have none, so calls are followed.
use crate::elf::{Arch, Data, Elf, Fix, Parts, R, Sec, Seg, Sym, cstr, text, u16a, u32a, u64a};

pub fn parse(data: Data) -> R<Elf> {
    let d = &data[..];
    let pe = u32a(d, 0x3c)? as usize;
    if d.get(pe..pe.saturating_add(4)) != Some(b"PE\0\0") { return Err("this is an old DOS or 16-bit Windows program, which ERE does not read".into()) }
    let coff = pe + 4;
    let machine = u16a(d, coff)?;
    let arch = match machine { 0x8664 => Arch::X64, 0x14c => Arch::X86, 0xaa64 => Arch::Arm64, 0x1c0 | 0x1c2 | 0x1c4 => Arch::Arm, 0x5064 => Arch::Riscv64, 0x5032 => Arch::Riscv32, m => return Err(format!("this Windows file is for processor {m:#x}, which ERE does not disassemble yet")) };
    let nsec = u16a(d, coff + 2)? as usize;
    let (sym_at, sym_n) = (u32a(d, coff + 8)? as usize, u32a(d, coff + 12)? as usize);
    let opt = coff + 20;
    let magic = u16a(d, opt)?;
    let wide = match magic { 0x20b => true, 0x10b => false, _ => return Err("the Windows header is damaged".into()) };
    let base = if wide { u64a(d, opt + 24)? } else { u32a(d, opt + 28)? as u64 };
    let dirs = opt + if wide { 112 } else { 96 };
    let ndir = u32a(d, dirs - 4)?.min(16) as usize;
    let dir = |i: usize| if i < ndir { (u32a(d, dirs + i * 8).unwrap_or(0) as u64, u32a(d, dirs + i * 8 + 4).unwrap_or(0) as u64) } else { (0, 0) };
    let subsystem = u16a(d, opt + 68)?;
    let mut p = Parts { pie: arch != Arch::X86, entry: u32a(d, opt + 16)? as u64 + base, ..Default::default() };
    if p.entry == base { p.entry = 0 }
    let tab = opt + u16a(d, coff + 16)? as usize;
    for i in 0..nsec {
        let s = tab + i * 40;
        let Some(n) = d.get(s..s + 8) else { break };
        let (vs, va, rs, ro, ch) = (u32a(d, s + 8)? as u64, u32a(d, s + 12)? as u64 + base, u32a(d, s + 16)? as usize, u32a(d, s + 20)? as usize, u32a(d, s + 36)?);
        let have = rs.min(d.len().saturating_sub(ro)).min(if vs > 0 { vs as usize } else { rs });
        let mut name = text(&n[..memchr::memchr(0, n).unwrap_or(8)]);
        // Long names live in the string table after the symbols.
        if let Some(k) = name.strip_prefix('/').and_then(|k| k.parse::<usize>().ok()) && sym_at > 0 { name = text(cstr(d, sym_at + sym_n * 18 + k)) }
        if have > 0 || vs > 0 { p.segs.push(Seg { va, off: ro.min(d.len()), len: have, mem: vs.max(have as u64), exec: ch & 0x2000_0000 != 0 }) }
        p.secs.push(Sec { name, va, off: ro, len: have, kind: 0, link: 0, entry: 0 });
    }
    let segs = p.segs.clone();
    let at = |rva: u64| { let va = base + rva; segs.iter().find(|s| va >= s.va && va - s.va < s.len as u64).map(|s| s.off + (va - s.va) as usize) };
    let ptr = if wide { 8 } else { 4 };
    let word = |o: usize| if wide { u64a(d, o) } else { u32a(d, o).map(|v| v as u64) };

    let (xr, xs) = dir(0);
    if xr != 0 && let Some(o) = at(xr) {
        let g = |k| u32a(d, o + k).unwrap_or(0) as u64;
        let (nf, nn, ft, nt, ot, first) = (g(20).min(1 << 20), g(24).min(1 << 20), g(28), g(32), g(36), g(16));
        let mut named = crate::fast::HashSet::default();
        for i in 0..nn {
            let (Some(a), Some(b)) = (at(nt + i * 4), at(ot + i * 2)) else { break };
            let (Ok(n), Ok(k)) = (u32a(d, a), u16a(d, b)) else { break };
            let Some(f) = at(ft + k as u64 * 4).and_then(|o| u32a(d, o).ok()) else { continue };
            named.insert(k as u64);
            // An address inside the export table itself is a forward to another file.
            if (f as u64) >= xr && (f as u64) < xr + xs { continue }
            if let Some(no) = at(n as u64) { let v = base + f as u64; let func = segs.iter().any(|s| s.exec && v >= s.va && v - s.va < s.len as u64); p.syms.push(Sym { name: text(cstr(d, no)), value: v, defined: true, dynamic: true, func, size: 0 }) }
        }
        for k in 0..nf { if !named.contains(&k) && let Some(f) = at(ft + k * 4).and_then(|o| u32a(d, o).ok()).filter(|f| *f != 0) { let v = base + f as u64; let func = segs.iter().any(|s| s.exec && v >= s.va && v - s.va < s.len as u64); p.syms.push(Sym { name: format!("export_{}", k + first), value: v, defined: true, dynamic: true, func, size: 0 }) } }
    }
    let import = |thunks: u64, names: u64, p: &mut Parts| for k in 0..1u64 << 16 {
        let Some(v) = at(names + k * ptr).and_then(|o| word(o).ok()).filter(|v| *v != 0) else { break };
        let name = if v >> (ptr * 8 - 1) & 1 != 0 { format!("ordinal_{}", v & 0xffff) } else { match at(v & 0x7fff_ffff) { Some(o) => text(cstr(d, o + 2)), None => break } };
        p.fixups.push((base + thunks + k * ptr, Fix::Import { name, add: 0, weak: false }));
    };
    let mut o = at(dir(1).0).filter(|_| dir(1).0 != 0);
    for _ in 0..4096 { let Some(q) = o else { break }; let (Ok(l), Ok(n), Ok(t)) = (u32a(d, q), u32a(d, q + 12), u32a(d, q + 16)) else { break }; if n == 0 || t == 0 { break } import(t as u64, if l != 0 { l } else { t } as u64, &mut p); o = Some(q + 20) }
    let mut o = at(dir(13).0).filter(|_| dir(13).0 != 0);
    for _ in 0..4096 { let Some(q) = o else { break }; let (Ok(t), Ok(l)) = (u32a(d, q + 12), u32a(d, q + 16)) else { break }; if t == 0 || l == 0 { break } import(t as u64, l as u64, &mut p); o = Some(q + 32) }

    // The exception table gives the exact range of every function that is not a leaf.
    let (er, es) = dir(3);
    if er != 0 && let Some(o) = at(er) {
        p.listed = true;
        match arch {
            Arch::X64 => for i in 0..es as usize / 12 {
                let (Ok(a), Ok(b), Ok(u)) = (u32a(d, o + i * 12), u32a(d, o + i * 12 + 4), u32a(d, o + i * 12 + 8)) else { break };
                if a == 0 || b <= a { continue }
                p.starts.push((base + a as u64, (b - a) as u64));
                // A record chained to another describes a piece split off from that function.
                let mut u = at(u as u64);
                let mut parent = None;
                for _ in 0..8 { let Some(q) = u else { break }; let (Some(&f), Some(&n)) = (d.get(q), d.get(q + 2)) else { break }; if f >> 3 & 4 == 0 { break } let c = q + 4 + (n as usize + 1 & !1) * 2; let (Ok(s), Ok(w)) = (u32a(d, c), u32a(d, c + 8)) else { break }; parent = Some(base + s as u64); u = at(w as u64) }
                if let Some(q) = parent { p.pieces.insert(base + a as u64, q); }
            },
            Arch::Arm64 | Arch::Arm => for i in 0..es as usize / 8 {
                let (Ok(a), Ok(u)) = (u32a(d, o + i * 8), u32a(d, o + i * 8 + 4)) else { break };
                if a == 0 { continue }
                let unit = if arch == Arch::Arm64 { 4 } else { 2 };
                let n = if u & 3 != 0 { u >> 2 & 0x7ff } else { at(u as u64).and_then(|o| u32a(d, o).ok()).unwrap_or(0) & 0x3ffff };
                p.starts.push((base + a as u64, (n * unit) as u64));
            },
            _ => {}
        }
    }
    // MinGW and Go keep a symbol table.
    if sym_at > 0 && sym_n < 1 << 24 {
        let strs = sym_at + sym_n * 18;
        let mut k = 0;
        while k < sym_n {
            let o = sym_at + k * 18;
            let Some(r) = d.get(o..o + 18) else { break };
            let (v, s, ty, class) = (u32a(r, 8)?, u16a(r, 12)?, u16a(r, 14)?, r[16]);
            if s > 0 && (s as usize) <= p.secs.len() && matches!(class, 2 | 3) && !(class == 3 && v == 0 && r[17] > 0) {
                let name = if r[..4] == [0; 4] { text(cstr(d, strs + u32a(r, 4)? as usize)) } else { text(&r[..memchr::memchr(0, &r[..8]).unwrap_or(8)]) };
                p.syms.push(Sym { name: if arch == Arch::X86 { name.strip_prefix('_').map(String::from).unwrap_or(name) } else { name }, value: p.secs[s as usize - 1].va + v as u64, defined: true, dynamic: false, func: ty == 0x20, size: 0 });
            }
            k += 1 + r[17] as usize;
        }
    }
    p.id = debug_info(d, &at, dir(6)).map(|x| x.0);
    if subsystem == 1 { p.notes.push("this is a Windows driver or kernel component".into()) } else if (10..=13).contains(&subsystem) { p.notes.push("this is a UEFI firmware module".into()) }
    if dir(14).0 != 0 { p.notes.push("this is a .NET program: most of its logic is bytecode, which ERE does not read yet; what follows is only its native part".into()) }
    // Code that is nearly random is packed or encrypted.
    for s in p.segs.iter().filter(|s| s.exec && s.len > 16384) { if crate::ident::entropy(&d[s.off..s.off + s.len]) > 7.6 { p.notes.push("the code looks packed or encrypted, so what follows may describe only the unpacker".into()); break } }
    Elf::build(data, "PE", arch, p)
}
/// The identifier that ties this file to its PDB, and the PDB's name.
fn debug_info(d: &[u8], at: &impl Fn(u64) -> Option<usize>, (r, n): (u64, u64)) -> Option<(String, String)> {
    let o = at(r).filter(|_| r != 0)?;
    for i in 0..(n as usize / 28).min(32) {
        let q = o + i * 28;
        if u32a(d, q + 12).ok()? != 2 { continue }
        let f = u32a(d, q + 24).ok()? as usize;
        if d.get(f..f + 4)? == b"RSDS" { return Some((d.get(f + 4..f + 24)?.iter().map(|b| format!("{b:02x}")).collect(), text(cstr(d, f + 24)))) }
    }
    None
}
/// The short header UEFI uses for the early drivers, which run straight from flash.
pub fn terse(data: Data) -> R<Elf> {
    let d = &data[..]; let machine = u16a(d, 2)?; let arch = match machine { 0x8664 => Arch::X64, 0x14c => Arch::X86, 0xaa64 => Arch::Arm64, 0x1c0 | 0x1c2 | 0x1c4 => Arch::Arm, 0x5064 => Arch::Riscv64, m => return Err(format!("this UEFI file is for processor {m:#x}, which ERE does not disassemble yet")) };
    let (n, gone, base) = (*d.get(4).ok_or("the file ends early")? as usize, u16a(d, 6)? as usize, u64a(d, 16)?); let mut p = Parts { pie: true, entry: base + u32a(d, 8)? as u64, ..Default::default() };
    for i in 0..n { let s = 40 + i * 40; let Some(nm) = d.get(s..s + 8) else { break }; let (vs, va, rs, ro, ch) = (u32a(d, s + 8)? as u64, u32a(d, s + 12)? as u64 + base, u32a(d, s + 16)? as usize, (u32a(d, s + 20)? as usize + 40).saturating_sub(gone), u32a(d, s + 36)?); let have = rs.min(d.len().saturating_sub(ro)); p.segs.push(Seg { va, off: ro.min(d.len()), len: have, mem: vs.max(have as u64), exec: ch & 0x2000_0000 != 0 }); p.secs.push(Sec { name: text(&nm[..memchr::memchr(0, nm).unwrap_or(8)]), va, off: ro, len: have, kind: 0, link: 0, entry: 0 }) }
    if p.entry != base { p.starts.push((p.entry, 0)) }
    Elf::build(data, "UEFI terse image", arch, p)
}
