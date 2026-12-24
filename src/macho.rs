//! Mac and iPhone programs: thin or universal, Intel and ARM. Function starts and imports come from
//! the tables the linker writes for the system's own loader.
use crate::elf::{Arch, Data, Elf, Fix, Parts, R, Sec, Seg, Sym, be32, cstr, text, u16a, u32a, u64a};

/// The programs inside a universal file: (processor type, offset, size).
pub fn slices(d: &[u8]) -> Vec<(u32, usize, usize)> {
    if d.get(..4) != Some(b"\xca\xfe\xba\xbe") { return vec![] }
    let g = |o| be32(d, o).unwrap_or(0);
    (0..g(4).min(30) as usize).map(|i| (g(8 + i * 20), g(16 + i * 20) as usize, g(20 + i * 20) as usize)).filter(|s| s.1.saturating_add(s.2) <= d.len()).collect()
}
pub fn cpu(c: u32) -> &'static str { match c { 0x0100_0007 => "x86-64", 0x0100_000c => "ARM64", 7 => "x86 32-bit", 12 => "ARM 32-bit", 0x0200_000c => "ARM64 (32-bit pointers)", _ => "another processor" } }

pub fn parse(data: Data) -> R<Elf> {
    let s = slices(&data);
    if data.starts_with(b"\xca\xfe\xba\xbe") {
        // Every program inside says the same thing; Intel's can also be run in the emulator.
        let k = s.iter().find(|s| s.0 == 0x0100_0007).or_else(|| s.iter().find(|s| s.0 == 0x0100_000c)).ok_or("this universal file holds no 64-bit Intel or ARM program")?;
        let all: Vec<&str> = s.iter().map(|s| cpu(s.0)).collect();
        let mut e = thin(Data::Own(data[k.1..k.1 + k.2].to_vec()))?;
        e.notes.push(format!("universal file with {}; this is the {} one", all.join(" and "), cpu(k.0)));
        return Ok(e);
    }
    thin(data)
}
fn uleb(d: &[u8], o: &mut usize) -> Option<u64> { let (mut v, mut s) = (0u64, 0); loop { let b = *d.get(*o)?; *o += 1; if s < 64 { v |= ((b & 0x7f) as u64) << s } if b & 0x80 == 0 { return Some(v) } s += 7 } }
fn sleb(d: &[u8], o: &mut usize) -> Option<i64> { let (mut v, mut s) = (0i64, 0); loop { let b = *d.get(*o)?; *o += 1; if s < 64 { v |= ((b & 0x7f) as i64) << s } s += 7; if b & 0x80 == 0 { if b & 0x40 != 0 && s < 64 { v |= -1 << s } return Some(v) } } }

fn thin(data: Data) -> R<Elf> {
    let d = &data[..];
    if u32a(d, 0)? != 0xfeed_facf { return Err("this program inside the file is not 64-bit".into()) }
    let arch = match u32a(d, 4)? { 0x0100_0007 => Arch::X64, 0x0100_000c => Arch::Arm64, c => return Err(format!("this Mac file is for processor {c:#x}, which ERE does not read")) };
    let mut p = Parts { pie: true, ..Default::default() };
    let (mut starts, mut symtab, mut chained, mut info, mut code) = (None, None, None, None, vec![]);
    let mut entry = None;
    let mut o = 32;
    for _ in 0..u32a(d, 16)?.min(1 << 16) {
        let (Ok(cmd), Ok(n)) = (u32a(d, o), u32a(d, o + 4)) else { break };
        let n = n as usize;
        if n < 8 || o + n > d.len() { break }
        let g = |k| u32a(d, o + k).unwrap_or(0) as usize;
        match cmd {
            0x19 => {
                let seg = text(&d[o + 8..o + 24]).trim_end_matches('\0').to_string();
                let (va, vs, fo, fs) = (u64a(d, o + 24)?, u64a(d, o + 32)?, u64a(d, o + 40)? as usize, u64a(d, o + 48)? as usize);
                let exec = g(60) & 4 != 0;
                if seg != "__PAGEZERO" && seg != "__LINKEDIT" { p.segs.push(Seg { va, off: fo.min(d.len()), len: fs.min(d.len().saturating_sub(fo)), mem: vs, exec }) } else { p.segs.push(Seg { va, off: 0, len: 0, mem: 0, exec: false }) }
                for k in 0..g(64).min(255) {
                    let s = o + 72 + k * 80;
                    if s + 80 > o + n { break }
                    let name = text(&d[s..s + 16]).trim_end_matches('\0').to_string();
                    let (a, len, so, fl, r2) = (u64a(d, s + 32)?, u64a(d, s + 40)? as usize, u32a(d, s + 48)? as usize, u32a(d, s + 64)?, u32a(d, s + 72)?);
                    if fl & 0xff == 8 || name == "__stub_helper" { p.stubs.push((a, a + len as u64, if fl & 0xff == 8 { r2.max(1) as u64 } else { 1 })) }
                    code.push(fl & 0x8000_0400 != 0 || name == "__text");
                    p.secs.push(Sec { name, va: a, off: so, len: len.min(d.len().saturating_sub(so)), kind: 0, link: 0, entry: 0 });
                }
            }
            0x2 => symtab = Some((g(8), g(12), g(16))),
            0x26 => starts = Some((g(8), g(12))),
            0x8000_0034 => chained = Some((g(8), g(12))),
            0x22 | 0x8000_0022 => info = Some([(g(8), g(12)), (g(16), g(20)), (g(24), g(28)), (g(32), g(36))]),
            0x8000_0028 => entry = Some(u64a(d, o + 8)?),
            0x1b => p.id = d.get(o + 8..o + 24).map(|b| b.iter().map(|x| format!("{x:02x}")).collect()),
            0x2c if g(16) != 0 => p.notes.push("the code is encrypted (App Store copy protection), so the instructions shown are not the real ones".into()),
            _ => {}
        }
        o += n;
    }
    let base = p.segs.iter().filter(|s| s.len > 0 && s.off == 0).map(|s| s.va).next().unwrap_or(0);
    if let Some(e) = entry { p.entry = base + e }
    if let Some((at, n)) = starts {
        p.listed = true;
        let (mut q, mut a) = (at, base);
        while q < at + n { match uleb(d, &mut q) { Some(0) | None => break, Some(v) => { a = a.wrapping_add(v); p.starts.push((a, 0)) } } }
        // Some linkers leave the list empty.
        if p.starts.is_empty() { p.listed = false }
    }
    let mut names = vec![];
    if let Some((so, n, st)) = symtab {
        for i in 0..n.min(1 << 24) {
            let o = so + i * 16;
            let Some(r) = d.get(o..o + 16) else { break };
            let (ty, sect, v) = (r[4], r[5] as usize, u64a(r, 8)?);
            let s = cstr(d, st.saturating_add(u32a(r, 0)? as usize));
            let s = s.strip_prefix(b"_").unwrap_or(s);
            names.push(text(s));
            if ty & 0xe0 != 0 { continue } // debugging records
            let def = ty & 0xe == 0xe;
            p.syms.push(Sym { name: text(s), value: if def { v } else { 0 }, defined: def, dynamic: ty & 1 != 0, func: def && !p.listed && sect > 0 && code.get(sect - 1) == Some(&true), size: 0 });
        }
    }
    if let Some((o, _)) = chained { chains(d, o, base, &mut p); }
    if let Some(t) = info {
        rebase(d, t[0], &mut p);
        for k in 1..4 { bind(d, t[k], k == 3, &mut p); }
    }
    // Unused placeholders for the segments the opcodes count but the program does not map.
    p.segs.retain(|s| s.mem > 0);
    Elf::build(data, "Mach-O", arch, p)
}
/// The modern scheme: pointers in each page linked into a chain, with the target packed into the pointer.
fn chains(d: &[u8], h: usize, base: u64, p: &mut Parts) -> Option<()> {
    let g = |o: usize| u32a(d, o).ok();
    let (starts, imports, syms, n, fmt) = (h + g(h + 4)? as usize, h + g(h + 8)? as usize, h + g(h + 12)? as usize, g(h + 16)?.min(1 << 20) as usize, g(h + 20)?);
    let mut names = vec![];
    for i in 0..n {
        let (at, add, weak) = match fmt { 1 => { let v = g(imports + i * 4)?; (v >> 9, 0, v >> 8 & 1) } 2 => { let v = g(imports + i * 8)?; (v >> 9, g(imports + i * 8 + 4)? as i32 as i64 as u64, v >> 8 & 1) } _ => { let v = u64a(d, imports + i * 16).ok()?; ((v >> 32) as u32, u64a(d, imports + i * 16 + 8).ok()?, (v >> 16) as u32 & 1) } };
        let s = cstr(d, syms + at as usize);
        names.push((text(s.strip_prefix(b"_").unwrap_or(s)), add, weak != 0));
    }
    for k in 0..g(starts)?.min(256) as usize {
        let so = g(starts + 4 + k * 4)? as usize;
        if so == 0 { continue }
        let s = starts + so;
        let (page, kind, seg, count) = (u16a(d, s + 4).ok()? as u64, u16a(d, s + 6).ok()?, u64a(d, s + 8).ok()?, u16a(d, s + 20).ok()? as usize);
        let arm = matches!(kind, 1 | 7 | 9 | 10 | 12);
        let step = if matches!(kind, 1 | 9 | 12) { 8 } else { 4 };
        for q in 0..count {
            let first = u16a(d, s + 22 + q * 2).ok()?;
            if first == 0xffff { continue }
            let mut a = base + seg + q as u64 * page + first as u64;
            for _ in 0..page / 4 {
                let Some(o) = p.segs.iter().find(|s| a >= s.va && a - s.va < s.len as u64).map(|s| s.off + (a - s.va) as usize) else { break };
                let v = u64a(d, o).ok()?;
                let (bound, auth) = if arm { (v >> 62 & 1 != 0, v >> 63 != 0) } else { (v >> 63 != 0, false) };
                let next = if arm { v >> 51 & 0x7ff } else { v >> 51 & 0xfff };
                if bound {
                    let ord = if arm { v & if kind == 12 { 0xff_ffff } else { 0xffff } } else { v & 0xff_ffff } as usize;
                    let extra = if arm { if auth { 0 } else { ((v >> 32 & 0x7ffff) << 45) as i64 as u64 >> 45 } } else { v >> 24 & 0xff };
                    if let Some(x) = names.get(ord) { p.fixups.push((a, Fix::Import { name: x.0.clone(), add: x.1.wrapping_add(extra), weak: x.2 })) }
                } else {
                    let t = if arm { if auth { base + (v & 0xffff_ffff) } else { let t = v & 0x7ff_ffff_ffff; if kind == 1 { t } else { base + t } } } else { let t = v & 0xf_ffff_ffff; if kind == 2 { t } else { base + t } };
                    p.fixups.push((a, Fix::Ptr(t)));
                }
                if next == 0 { break }
                a += next * step;
            }
        }
    }
    Some(())
}
fn rebase(d: &[u8], (o, n): (usize, usize), p: &mut Parts) -> Option<()> {
    let (mut q, end, mut a) = (o, o + n, 0u64);
    let mut hits = vec![];
    while q < end && hits.len() < 1 << 24 {
        let b = *d.get(q)?;
        q += 1;
        let k = (b & 15) as u64;
        let mut run = |a: &mut u64, n: u64, skip: u64| for _ in 0..n.min(1 << 22) { hits.push(*a); *a = a.wrapping_add(8 + skip) };
        match b >> 4 { 0 => break, 2 => a = p.segs.get(k as usize)?.va.wrapping_add(uleb(d, &mut q)?), 3 => a = a.wrapping_add(uleb(d, &mut q)?), 4 => a = a.wrapping_add(k * 8), 5 => run(&mut a, k, 0), 6 => { let n = uleb(d, &mut q)?; run(&mut a, n, 0) } 7 => { run(&mut a, 1, 0); a = a.wrapping_add(uleb(d, &mut q)?) } 8 => { let (n, s) = (uleb(d, &mut q)?, uleb(d, &mut q)?); run(&mut a, n, s) } _ => {} }
    }
    for a in hits { if let Some(v) = p.segs.iter().find(|s| a >= s.va && a - s.va < s.len as u64).and_then(|s| u64a(d, s.off + (a - s.va) as usize).ok()) { p.fixups.push((a, Fix::Ptr(v))) } }
    Some(())
}
fn bind(d: &[u8], (o, n): (usize, usize), lazy: bool, p: &mut Parts) -> Option<()> {
    let (mut q, end, mut a, mut name, mut add, mut weak) = (o, o + n, 0u64, String::new(), 0i64, false);
    let mut out = vec![];
    while q < end && out.len() < 1 << 22 {
        let b = *d.get(q)?;
        q += 1;
        let k = (b & 15) as u64;
        match b >> 4 {
            0 => if !lazy { break },
            2 => { uleb(d, &mut q)?; }
            4 => { let s = cstr(d, q); q += s.len() + 1; name = text(s.strip_prefix(b"_").unwrap_or(s)); weak = k & 1 != 0 }
            6 => add = sleb(d, &mut q)?,
            7 => a = p.segs.get(k as usize)?.va.wrapping_add(uleb(d, &mut q)?),
            8 => a = a.wrapping_add(uleb(d, &mut q)?),
            9..=12 => {
                let (count, skip, more) = match b >> 4 { 10 => (1, 0, uleb(d, &mut q)?), 11 => (1, 0, k * 8), 12 => (uleb(d, &mut q)?, uleb(d, &mut q)?, 0), _ => (1, 0, 0) };
                for _ in 0..count.min(1 << 20) { out.push((a, Fix::Import { name: name.clone(), add: add as u64, weak })); a = a.wrapping_add(8 + skip) }
                a = a.wrapping_add(more);
            }
            _ => {}
        }
    }
    // A lazily bound slot first points at a helper; the import is what matters.
    p.fixups.splice(0..0, out);
    Some(())
}
