//! Go programs carry a table of every function with its name and source file, for stack traces.
//! Stripping does not remove it, so a stripped Go program still names all of its functions.
use crate::elf::{Elf, Func};

pub struct Table { pub funcs: Vec<Func>, pub names: Vec<String>, pub files: Vec<Option<String>> }

pub fn find(e: &Elf) -> Option<Table> {
    let d = &e.data[..];
    let at = |o: usize| { let m = e.u32(o).ok()?; (matches!(m, 0xffff_fff1 | 0xffff_fff0 | 0xffff_fffa | 0xffff_fffb) && d.get(o + 4..o + 6) == Some(&[0, 0]) && matches!(d.get(o + 6), Some(1 | 2 | 4)) && d.get(o + 7) == Some(&(e.arch.ptr() as u8))).then_some(o) };
    if let Some(s) = e.secs.iter().find(|s| s.name.ends_with("gopclntab")) { return table(e, at(s.off)?) }
    if e.format == "ELF" && !e.secs.is_empty() && !e.secs.iter().any(|s| s.name.contains("go.buildinfo") || s.name == ".data.rel.ro.gopclntab") { return None }
    if e.format == "Mach-O" || e.format == "raw image" || e.format == "ELF object" { return None }
    for s in e.segs.iter() {
        let b = &d[s.off..s.off + s.len];
        for m in [[0xf1u8, 0xff, 0xff, 0xff, 0, 0], [0xf0, 0xff, 0xff, 0xff, 0, 0], [0xfa, 0xff, 0xff, 0xff, 0, 0]] {
            for p in memchr::memmem::find_iter(b, &m) { if let Some(t) = at(s.off + p).and_then(|o| table(e, o)) { return Some(t) } }
        }
    }
    None
}
fn table(e: &Elf, h: usize) -> Option<Table> {
    let d = &e.data[..];
    let p = e.arch.ptr();
    let g = |k: usize| e.word(h + 8 + k * p).ok();
    let ver = e.u32(h).ok()?;
    let n = g(0)? as usize;
    if n == 0 || n > 1 << 24 { return None }
    let new = matches!(ver, 0xffff_fff0 | 0xffff_fff1);
    let (mut text, names, cus, files, pcs, funcs) = if new { (g(2)?, h + g(3)? as usize, h + g(4)? as usize, h + g(5)? as usize, h + g(6)? as usize, h + g(7)? as usize) } else if ver == 0xffff_fffa { (0, h + g(2)? as usize, h + g(3)? as usize, h + g(4)? as usize, h + g(5)? as usize, h + g(6)? as usize) } else { (0, h, h, h, h, h + 8 + p) };
    if new && (text == 0 || !e.is_code(text)) { text = e.secs.iter().find(|s| s.name == ".text" || s.name == "__text").map(|s| s.va)?; }
    let z = if new { 4 } else { p };
    let row = |i: usize| -> Option<(u64, usize)> { let o = funcs + i * 2 * z; if new { Some((text + e.u32(o).ok()? as u64, e.u32(o + 4).ok()? as usize)) } else { Some((e.word(o).ok()?, e.word(o + p).ok()? as usize)) } };
    let str_at = |o: usize| String::from_utf8_lossy(crate::elf::cstr(d, o)).into_owned();
    let mut t = Table { funcs: vec![], names: vec![], files: vec![] };
    for i in 0..n {
        let (a, fo) = row(i)?;
        let b = if new { text + e.u32(funcs + (i + 1) * 2 * z).ok()? as u64 } else { e.word(funcs + (i + 1) * 2 * p).ok()? };
        if !e.is_code(a) || b <= a { if i < 4 { return None } continue }
        let f = funcs + fo - if ver == 0xffff_fffb { 8 + p } else { 0 };
        let q = f + if new { 4 } else { p };
        let name = str_at(names + e.u32(q).ok()? as usize);
        // The file is found through a small program: a list of (change in value, change in address).
        let file = (|| { if ver == 0xffff_fffb { return None } let pcfile = e.u32(q + 16).ok()? as usize; let cu = e.u32(q + 28).ok()? as usize; let mut o = pcs + pcfile; let mut v = 0u32; let mut s = 0; loop { let b = *d.get(o)?; o += 1; v |= ((b & 0x7f) as u32) << s; if b & 0x80 == 0 { break } s += 7; if s > 28 { return None } } let k = ((v >> 1) as i32 ^ -((v & 1) as i32)) - 1; let fo = e.u32(cus + (cu + usize::try_from(k).ok()?) * 4).ok()?; (fo != u32::MAX).then(|| str_at(files + fo as usize)) })();
        t.funcs.push(Func { start: a, end: b, thumb: false });
        t.names.push(name);
        t.files.push(file.filter(|f| !f.is_empty()));
    }
    (!t.funcs.is_empty()).then_some(t)
}
