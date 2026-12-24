//! A loaded program, whatever its format or processor. Nothing is parsed ahead of the question:
//! opening a file reads its headers only, and symbols, functions and imports are worked out on first use.
//! Functions come from what the file already records (unwind tables, exception data, function-start
//! lists, symbols, Go's line table); only when a file records nothing are they found by following calls.
use crate::isa;
use memmap2::Mmap;
use std::{borrow::Cow, collections::{BTreeMap}, fs::File, ops::Deref, sync::OnceLock};
use crate::fast::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch { X64, X86, Arm64, Arm, Riscv64, Riscv32, Mips, Ppc, Ppc64 }
impl Arch {
    pub fn name(self) -> &'static str { match self { Arch::X64 => "x86-64", Arch::X86 => "x86 32-bit", Arch::Arm64 => "ARM64", Arch::Arm => "ARM 32-bit", Arch::Riscv64 => "RISC-V 64", Arch::Riscv32 => "RISC-V 32", Arch::Mips => "MIPS 32", Arch::Ppc => "PowerPC", Arch::Ppc64 => "PowerPC 64" } }
    pub fn ptr(self) -> usize { match self { Arch::X64 | Arch::Arm64 | Arch::Riscv64 | Arch::Ppc64 => 8, _ => 4 } }
    pub fn ppc(self) -> bool { matches!(self, Arch::Ppc | Arch::Ppc64) }
    pub fn x86(self) -> bool { matches!(self, Arch::X64 | Arch::X86) }
}
/// The bytes of a file, or a piece of one: a slice of a fat binary, or an image inside firmware.
pub enum Data { Map(Mmap), Own(Vec<u8>), Part(std::sync::Arc<Vec<u8>>) }
impl Deref for Data { type Target = [u8]; fn deref(&self) -> &[u8] { match self { Data::Map(m) => m, Data::Own(v) => v, Data::Part(v) => v } } }
impl Data {
    /// A file, or a part of one: `firmware.fd::DxeCore`, `app.jar::Main.class`, `flash.bin::0x40000`.
    pub fn open(path: &str) -> R<Data> {
        if let Some((f, name)) = path.split_once("::") && !std::path::Path::new(path).exists() {
            // Taking firmware apart again for every question would be waste: the last few parts are kept.
            type Kept = Vec<(String, Option<std::time::SystemTime>, std::sync::Arc<Vec<u8>>)>; static KEPT: std::sync::Mutex<Kept> = std::sync::Mutex::new(vec![]); let when = std::fs::metadata(f).and_then(|m| m.modified()).ok();
            if let Ok(k) = KEPT.lock() && let Some(x) = k.iter().find(|x| x.0 == path && x.1 == when) { return Ok(Data::Part(x.2.clone())) }
            let d = Data::open(f)?; let b = std::sync::Arc::new(crate::what::file(&d, f).find(&d, name).ok_or_else(|| format!("no part called {name} in {f}; `ere identify` lists them"))?); if b.len() < 64 << 20 && let Ok(mut k) = KEPT.lock() { if k.len() > 11 { k.remove(0); } k.push((path.into(), when, b.clone())) } return Ok(Data::Part(b));
        }
        let f = File::open(path).map_err(|e| format!("{path}: {e}"))?;
        if f.metadata().is_ok_and(|m| m.is_dir()) { return Err(format!("{path} is a folder")); }
        // SAFETY: a private read-only map; every access is bounds-checked.
        unsafe { Mmap::map(&f) }.map(Data::Map).map_err(|e| format!("{path}: {e}"))
    }
    /// Map a range in one call instead of thousands of page faults. Failure is harmless.
    pub fn prefault(&self, off: usize, len: usize) { #[cfg(target_os = "linux")] if let Data::Map(m) = self { let _ = m.advise_range(memmap2::Advice::PopulateRead, off, len); } #[cfg(not(target_os = "linux"))] let _ = (off, len); }
}
#[derive(Clone, Copy, Debug)]
pub struct Seg { pub va: u64, pub off: usize, pub len: usize, pub mem: u64, pub exec: bool }
/// Address to name and size.
pub type Names = HashMap<u64, (String, u64)>;
#[derive(Clone, Debug)]
pub struct Sec { pub name: String, pub va: u64, pub off: usize, pub len: usize, pub kind: u32, pub link: u32, pub entry: u64 }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Func { pub start: u64, pub end: u64, pub thumb: bool }
impl Func { /** Where a call goes: ARM marks Thumb code in the lowest bit. */ pub fn entry(&self) -> u64 { self.start | self.thumb as u64 } }
#[derive(Clone, Debug)]
pub struct Sym { pub name: String, pub value: u64, pub defined: bool, pub dynamic: bool, pub func: bool, pub size: u64 }
/// What the loader writes into a pointer before the program runs.
#[derive(Clone, Debug, PartialEq)]
pub enum Fix { Ptr(u64), Import { name: String, add: u64, weak: bool }, Pick(u64) }

#[derive(Default)]
pub struct Parts {
    pub segs: Vec<Seg>, pub secs: Vec<Sec>, pub pie: bool, pub be: bool, pub entry: u64,
    pub syms: Vec<Sym>, pub starts: Vec<(u64, u64)>, pub fixups: Vec<(u64, Fix)>, pub stubs: Vec<(u64, u64, u64)>,
    pub notes: Vec<String>, pub eh: Option<(u64, usize, usize)>, pub got: u64, pub id: Option<String>, pub machine_word: u32,
    /// The file lists its functions, so none need to be searched for.
    pub listed: bool, pub pieces: HashMap<u64, u64>,
}
pub struct Elf {
    pub data: Data, pub format: &'static str, pub arch: Arch, pub be: bool, pub pie: bool, pub entry: u64,
    pub segs: Vec<Seg>, pub secs: Vec<Sec>, pub notes: Vec<String>,
    /// Address the code of a position-independent 32-bit x86 file measures its data from.
    pub got: u64,
    eh: Option<(u64, usize, usize)>,
    syms: Vec<Sym>, starts: Vec<(u64, u64)>, stubs: Vec<(u64, u64, u64)>, id: Option<String>,
    pub e_flags: u32, listed: bool,
    /// Pieces of functions the file itself says were split off, and what they belong to.
    pub pieces: HashMap<u64, u64>,
    fixed: OnceLock<Vec<(u64, Fix)>>, extra: OnceLock<(Vec<Func>, bool)>, all: OnceLock<Vec<Func>>,
    imps: OnceLock<(Vec<String>, HashMap<u64, u32>)>, thunks: OnceLock<Vec<u64>>, exports: OnceLock<Vec<u64>>, unders: OnceLock<HashMap<u64, String>>, owned: OnceLock<HashMap<String, u64>>, outer: OnceLock<HashSet<String>>, /** Which function a split-off piece belongs to, once asked. */ pub piece: std::sync::Mutex<HashMap<u64, Option<u64>>>, /** Names for the C, worked out once. */ pub names: OnceLock<(std::sync::Arc<Names>, Vec<u64>)>, /** Functions of a 32-bit machine whose callers read a result of eight bytes. */ pub pairs: std::sync::Mutex<crate::fast::HashSet<u64>>, /** What functions take and give, and how deep in a chain of calls that was worked out. */ pub seen: std::sync::Mutex<HashMap<u64, (crate::dec::Proto, usize)>>, met: std::sync::Mutex<HashMap<u64, Func>>, /** Registers each function writes, with everything it calls. */ pub wrote: std::sync::Mutex<HashMap<u64, Option<[u64; 4]>>>, /** What functions take and give, once they have been read in full. */ pub known: std::sync::Mutex<HashMap<u64, crate::dec::Proto>>, tables: OnceLock<Vec<(u64, u64)>>, go: OnceLock<Option<crate::go::Table>>,
}
pub type R<T> = Result<T, String>;

fn rd<const N: usize>(d: &[u8], o: usize) -> R<[u8; N]> { o.checked_add(N).and_then(|e| d.get(o..e)).map(|s| s.try_into().unwrap()).ok_or_else(|| format!("the file ends early (at {o:#x})")) }
pub fn u16a(d: &[u8], o: usize) -> R<u16> { Ok(u16::from_le_bytes(rd(d, o)?)) }
pub fn u32a(d: &[u8], o: usize) -> R<u32> { Ok(u32::from_le_bytes(rd(d, o)?)) }
pub fn u64a(d: &[u8], o: usize) -> R<u64> { Ok(u64::from_le_bytes(rd(d, o)?)) }
pub fn be32(d: &[u8], o: usize) -> R<u32> { Ok(u32::from_be_bytes(rd(d, o)?)) }
pub fn cstr(d: &[u8], o: usize) -> &[u8] { let x = d.get(o..).unwrap_or(b""); &x[..memchr::memchr(0, x).unwrap_or(0)] }
pub fn text(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }

impl Elf {
    pub fn open(path: &str) -> R<Elf> { Elf::parse(Data::open(path)?).map_err(|m| if m.starts_with("not a program") { format!("{m}. `ere identify` shows what this file is") } else { m }) }
    pub fn parse(data: Data) -> R<Elf> {
        let m = data.get(..4).unwrap_or(b"");
        if m == b"\x7fELF" { return elf(data) }
        if m.starts_with(b"MZ") { return crate::pe::parse(data) }
        if m.starts_with(b"VZ") { return crate::pe::terse(data) }
        if crate::what::cortex_m(&data) {
            let b = crate::what::mcu_base(&data); let n = data.len() as u64; let mut v: Vec<u64> = (1..256).map_while(|i| crate::what::le32(&data, i * 4)).take_while(|x| *x == 0 || x & 1 == 1).map(|x| x as u64).collect(); let ok = |x: u64| x >= b && x - b < n;
            let mut e = Elf::raw(data, Arch::Arm, b, v.iter().copied().filter(|x| ok(*x)).collect(), false)?; let mut seen: HashMap<u64, u32> = HashMap::default(); for x in &v { *seen.entry(*x).or_default() += 1 } v.insert(0, 0);
            // A handler several interrupts share is the do-nothing default.
            for (i, x) in v.iter().enumerate() { if !ok(*x) || e.syms.iter().any(|s| s.value == *x) { continue } let name = if seen[x] > 1 { "Default_Handler".into() } else { match i { 1 => "Reset_Handler".into(), 2 => "NMI_Handler".into(), 3 => "HardFault_Handler".into(), 4 => "MemManage_Handler".into(), 5 => "BusFault_Handler".into(), 6 => "UsageFault_Handler".into(), 11 => "SVC_Handler".into(), 12 => "DebugMon_Handler".into(), 14 => "PendSV_Handler".into(), 15 => "SysTick_Handler".into(), 16.. => format!("Interrupt{}_Handler", i - 16), _ => continue } }; e.syms.push(Sym { name, value: *x, defined: true, dynamic: false, func: true, size: 0 }) }
            return Ok(e)
        }
        // A Java class file starts with the same bytes as a fat Mach-O; its version number tells them apart.
        if matches!(m, b"\xcf\xfa\xed\xfe") || (m == b"\xca\xfe\xba\xbe" && be32(&data, 4)? < 30) { return crate::macho::parse(data) }
        if m == b"\xce\xfa\xed\xfe" { return Err("32-bit Mac programs are not supported".into()) }
        Err("not a program ERE can read (ELF, PE or Mach-O)".into())
    }
    pub fn build(data: Data, format: &'static str, arch: Arch, p: Parts) -> R<Elf> {
        if !p.segs.iter().any(|s| s.exec) { return Err(format!("this {format} file contains no code")) }
        let fixed = OnceLock::new();
        if format != "ELF" { let mut f = p.fixups; f.sort_by_key(|x| x.0); f.dedup_by_key(|x| x.0); let _ = fixed.set(f); }
        Ok(Elf { data, format, arch, be: p.be, pie: p.pie, entry: p.entry, segs: p.segs, secs: p.secs, notes: p.notes, got: p.got, eh: p.eh, syms: p.syms, starts: p.starts, stubs: p.stubs, id: p.id, e_flags: p.machine_word, listed: p.listed, pieces: p.pieces, fixed, owned: OnceLock::new(), outer: OnceLock::new(), piece: Default::default(), names: OnceLock::new(), pairs: Default::default(), seen: Default::default(), unders: OnceLock::new(), met: Default::default(), wrote: Default::default(), known: Default::default(), extra: OnceLock::new(), all: OnceLock::new(), imps: OnceLock::new(), thunks: OnceLock::new(), exports: OnceLock::new(), tables: OnceLock::new(), go: OnceLock::new() })
    }
    /// A bare memory image, such as microcontroller firmware: all of it may be code.
    pub fn raw(data: Data, arch: Arch, base: u64, entries: Vec<u64>, be: bool) -> R<Elf> {
        let n = data.len();
        let seg = Seg { va: base, off: 0, len: n, mem: n as u64, exec: true };
        let entry = entries.first().copied().unwrap_or(base);
        Elf::build(data, "raw image", arch, Parts { segs: vec![seg], entry, be, starts: entries.into_iter().map(|e| (e, 0)).collect(), ..Default::default() })
    }

    /// Sizes the symbol table gives: (address, size).
    pub fn sizes(&self, mut f: impl FnMut(u64, u64)) { self.raw_symbols(|_, v, size, _, def, _| if def && size > 0 { f(v, size) }) }
    /// Is this address inside a named part of the file that holds data?
    pub fn sections_hold(&self, va: u64) -> bool { self.secs.iter().any(|s| s.va != 0 && va >= s.va && va - s.va < s.len as u64) }
    /// Can the program change what is here?
    pub fn read_only(&self, va: u64) -> bool { self.secs.iter().find(|s| s.va != 0 && va >= s.va && va - s.va < s.len as u64).is_some_and(|s| s.name.contains("rodata") || s.name.starts_with(".data.rel.ro") || s.name.starts_with(".rdata") || s.name.contains("const") || s.name == "__cstring" || s.name.starts_with("__literal") || s.name.starts_with(".text") || s.name == "__text") }
    pub fn off(&self, va: u64) -> Option<usize> { self.segs.iter().find(|s| va >= s.va && va - s.va < s.len as u64).map(|s| s.off + (va - s.va) as usize) }
    pub fn slice(&self, a: u64, b: u64) -> Option<&[u8]> {
        let s = self.segs.iter().find(|s| a >= s.va && a - s.va < s.len as u64)?;
        let o = (a - s.va) as usize;
        self.data.get(s.off + o..s.off + o.saturating_add(b.checked_sub(a)? as usize).min(s.len))
    }
    pub fn mapped(&self, va: u64) -> bool { self.segs.iter().any(|s| va >= s.va && va - s.va < s.mem) }
    pub fn is_code(&self, va: u64) -> bool { self.segs.iter().any(|s| s.exec && va >= s.va && va - s.va < s.len as u64) }
    pub fn u32(&self, o: usize) -> R<u32> { let b = rd(&self.data, o)?; Ok(if self.be { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }) }
    pub fn u64(&self, o: usize) -> R<u64> { let b = rd(&self.data, o)?; Ok(if self.be { u64::from_be_bytes(b) } else { u64::from_le_bytes(b) }) }
    /// A pointer-sized number at a file offset.
    pub fn word(&self, o: usize) -> R<u64> { if self.arch.ptr() == 8 { self.u64(o) } else { Ok(self.u32(o)? as u64) } }
    /// The pointer stored at an address, as the running program would see it.
    pub fn ptr_at(&self, va: u64) -> Option<u64> {
        let f = self.fixups();
        match f.binary_search_by_key(&va, |x| x.0) { Ok(i) => match f[i].1 { Fix::Ptr(p) => Some(p), _ => None }, Err(_) => self.word(self.off(va)?).ok().filter(|v| *v != 0) }
    }

    // Functions -----------------------------------------------------------------------------------
    fn eh_row(&self, i: usize) -> (u64, u64) {
        let (va, t, _) = self.eh.unwrap();
        let g = |o: usize| { let v = va.wrapping_add(self.u32(o).unwrap_or(0) as i32 as i64 as u64); if self.arch.ptr() == 4 { v & 0xffff_ffff } else { v } };
        (g(t + i * 8), g(t + i * 8 + 4))
    }
    fn eh_func(&self, i: usize) -> Option<Func> {
        let (start, fde) = self.eh_row(i);
        let o = self.off(fde)?;
        let cie = (o + 4).checked_sub(self.u32(o + 4).ok()? as usize)?;
        let len = match fde_enc(&self.data, cie)? & 0x0f { 0x0b | 0x03 => self.u32(o + 12).ok()? as u64, 0x0c | 0x04 => self.u64(o + 16).ok()?, 0x00 => self.word(o + 8 + self.arch.ptr()).ok()?, _ => return None };
        let mut end = start.checked_add(len)?;
        // Hand-written startup code may claim everything after it; the next function's record is exact.
        if i + 1 < self.eh?.2 { let n = self.eh_row(i + 1).0; if n > start { end = end.min(n) } }
        // A damaged table must not send later stages outside the code.
        (end > start && self.segs.iter().any(|s| s.exec && start >= s.va && end <= s.va + s.len as u64)).then_some(Func { start, end, thumb: false })
    }
    fn eh_at(&self, va: u64) -> Option<Func> {
        let (mut lo, mut hi) = (0, self.eh?.2);
        while lo < hi { let m = (lo + hi) / 2; if self.eh_row(m).0 <= va { lo = m + 1 } else { hi = m } }
        self.eh_func(lo.checked_sub(1)?).filter(|f| va < f.end)
    }
    /// Functions the unwind table does not cover, and whether they had to be worked out.
    fn extra(&self) -> &(Vec<Func>, bool) {
        self.extra.get_or_init(|| {
            // (start, size or 0, Thumb: known yes, known no, unknown)
            let mut s: Vec<(u64, u64, Option<bool>)> = self.starts.iter().map(|x| if self.arch == Arch::Arm { (x.0 & !1, x.1, if x.0 & 1 != 0 { Some(true) } else { None }) } else { (x.0, x.1, None) }).collect();
            self.raw_symbols(|_, v, size, func, def, _| if func && def && v != 0 { s.push(if self.arch == Arch::Arm { (v & !1, size, Some(v & 1 != 0)) } else { (v, size, None) }) });
            if let Some(g) = self.go() { s.extend(g.funcs.iter().map(|f| (f.start, f.end - f.start, None))) }
            let mut found = false;
            // Sorted, both lists can be walked side by side instead of searching one for each of the other.
            let mut order: Vec<(u64, u32)> = s.iter().enumerate().map(|(k, x)| (x.0, k as u32)).collect();
            order.sort_unstable();
            let rows = self.eh.map_or(0, |h| h.2);
            let (mut i, mut here, mut row) = (0, None::<Func>, if rows > 0 { self.eh_row(0).0 } else { u64::MAX });
            let mut left: Vec<_> = vec![];
            for (_, k) in order {
                let x = s[k as usize];
                let was = i;
                while i < rows && row <= x.0 { i += 1; row = if i < rows { self.eh_row(i).0 } else { u64::MAX } }
                if i != was { here = self.eh_func(i - 1) }
                let keep = self.is_code(x.0) && !here.is_some_and(|f| x.0 < f.end);
                if keep { left.push((x, row)) }
            }
            // The largest declared size wins where several names share an address.
            left.sort_unstable_by_key(|(x, _)| (x.0, std::cmp::Reverse(x.1), std::cmp::Reverse(x.2)));
            left.dedup_by_key(|x| x.0.0);
            let s = left;
            let listed = self.listed || self.eh.is_some() || self.go().is_some() || (self.format == "ELF" && self.secs.iter().any(|s| s.kind == 2 && s.len > 0));
            if !listed || s.is_empty() && self.eh.is_none() {
                found = true;
                return (isa::discover(self, &s.iter().map(|(x, _)| x.0 | (x.2 == Some(true)) as u64).collect::<Vec<_>>()), found);
            }
            let mut out: Vec<Func> = vec![];
            for i in 0..s.len() {
                let ((a, size, thumb), row) = s[i];
                if out.last().is_some_and(|p| a < p.end) { continue }
                let seg = self.segs.iter().find(|g| g.exec && a >= g.va && a - g.va < g.len as u64).unwrap();
                let sec = self.secs.iter().find(|c| a >= c.va && a - c.va < c.len as u64 && c.va != 0).map_or(u64::MAX, |c| c.va + c.len as u64);
                // Nor may it run into a function the unwind table lists.
                let next = s.get(i + 1).map_or(u64::MAX, |x| x.0.0);
                let end = if size > 0 { a.saturating_add(size) } else { next }.min(row).min(sec).min(seg.va + seg.len as u64);
                if end > a { let thumb = self.arch == Arch::Arm && thumb.unwrap_or_else(|| isa::looks_thumb(self, a)); out.push(Func { start: a, end, thumb }) }
            }
            (out, found)
        })
    }
    /// True when the file records no functions, so they were found by following calls.
    pub fn guessed(&self) -> bool { self.extra().1 }
    /// Does ARM code pass floats in float registers?
    pub fn hard_float(&self) -> bool { if self.arch == Arch::Mips { return self.secs.iter().find(|s| s.name == ".MIPS.abiflags").and_then(|s| self.data.get(s.off + 7)).is_none_or(|f| *f != 3) } self.e_flags & 0x400 != 0 }
    /// A function nothing lists, met by following a call: it runs to the next one known.
    pub fn meet(&self, entry: u64) {
        let thumb = self.arch == Arch::Arm && entry & 1 != 0; let a = if self.arch == Arch::Arm { entry & !1 } else { entry };
        if !self.is_code(a) { return }
        if let Some(f) = self.func_at(a) && f.start == a { if self.arch == Arch::Arm && f.thumb != thumb { self.met.lock().unwrap().insert(a, Func { thumb, ..f }); } return }
        let next = self.funcs().get(self.funcs().partition_point(|f| f.start <= a)).map_or(u64::MAX, |f| f.start);
        let end = self.secs.iter().find(|s| s.va != 0 && a >= s.va && a - s.va < s.len as u64).map_or(a + 4096, |s| s.va + s.len as u64);
        self.met.lock().unwrap().insert(a, Func { start: a, end: next.min(end), thumb });
    }
    pub fn func_at(&self, va: u64) -> Option<Func> {
        if let Ok(m) = self.met.try_lock() && !m.is_empty() && let Some(f) = m.get(&va) { return Some(*f) }
        if let Some(f) = self.eh_at(va) { return Some(f) }
        let x = &self.extra().0;
        x.get(x.partition_point(|f| f.start <= va).checked_sub(1)?).copied().filter(|f| va < f.end)
    }
    /// Every known function, by address.
    pub fn funcs(&self) -> &[Func] {
        self.all.get_or_init(|| {
            let mut v: Vec<Func> = (0..self.eh.map_or(0, |e| e.2)).filter_map(|i| self.eh_func(i)).collect();
            v.extend(self.extra().0.iter().copied());
            v.sort_unstable();
            v.dedup_by_key(|f| f.start);
            v
        })
    }
    pub fn go(&self) -> Option<&crate::go::Table> { self.go.get_or_init(|| crate::go::find(self)).as_ref() }

    // Symbols and imports ---------------------------------------------------------------------------
    /// (name bytes, value, size, is a function, is defined, is dynamic)
    fn raw_symbols(&self, mut f: impl FnMut(&[u8], u64, u64, bool, bool, bool)) {
        for s in &self.syms { f(s.name.as_bytes(), s.value, s.size, s.func, s.defined, s.dynamic) }
        if !self.format.starts_with("ELF") { return }
        let (d, w) = (&self.data[..], self.arch.ptr() == 8);
        for s in self.secs.iter().filter(|s| s.kind == 2 || s.kind == 11) {
            let Some(st) = self.secs.get(s.link as usize) else { continue };
            for i in 0..s.len / if w { 24 } else { 16 } {
                let o = s.off.saturating_add(i * if w { 24 } else { 16 });
                let g = || -> R<_> { Ok(if w { (self.u32(o)?, self.u64(o + 8)?, self.u64(o + 16)?, d[o + 4], self.u16(o + 6)?) } else { (self.u32(o)?, self.u32(o + 4)? as u64, self.u32(o + 8)? as u64, d[o + 12], self.u16(o + 14)?) }) };
                let Ok((n, v, size, info, sh)) = g() else { break };
                f(cstr(d, st.off.saturating_add(n as usize)), v, size, matches!(info & 15, 2 | 10), sh != 0 && sh != 0xfff1, s.kind == 11);
            }
        }
    }
    fn u16(&self, o: usize) -> R<u16> { let b = rd(&self.data, o)?; Ok(if self.be { u16::from_be_bytes(b) } else { u16::from_le_bytes(b) }) }
    /// Every named address: (name, address, is it defined here). ARM's Thumb marker bit is removed.
    pub fn symbols(&self, mut f: impl FnMut(&[u8], u64, bool)) {
        let arm = self.arch == Arch::Arm;
        // Markers for the assembler, not names.
        let mark = |n: &[u8]| n.starts_with(b".L") || n[0] == b'$' && matches!(n.get(1), Some(b'a' | b'd' | b't' | b'x')) && matches!(n.get(2), None | Some(b'.'));
        self.raw_symbols(|n, v, _, func, def, _| if !n.is_empty() && !mark(n) { f(n, if arm && func { v & !1 } else { v }, def) });
        if let Some(g) = self.go() { for (x, n) in g.funcs.iter().zip(&g.names) { f(n.as_bytes(), x.start, true) } }
    }
    /// Pointers in the tables code fetches addresses from, as (where, what), sorted. Reads only the
    /// relocations that land in those tables: a large library has tens of thousands of others.
    pub fn table_ptrs(&self) -> &[(u64, u64)] {
        self.tables.get_or_init(|| {
            let got: Vec<(u64, u64)> = self.secs.iter().filter(|s| s.name.starts_with(".got") || s.name == "__got").map(|s| (s.va, s.va + s.len as u64)).collect();
            let within = |a: u64| got.iter().any(|g| a >= g.0 && a < g.1);
            let mut v = vec![];
            if got.is_empty() { return v }
            let p = self.arch.ptr() as u64;
            if self.format != "ELF" { return self.fixups().iter().filter(|x| within(x.0)).filter_map(|x| match x.1 { Fix::Ptr(t) => Some((x.0, t)), _ => None }).collect() }
            if !self.pie { for g in &got { for a in (g.0..g.1).step_by(p as usize) { if let Some(t) = self.off(a).and_then(|o| self.word(o).ok()) && self.mapped(t) && t != 0 { v.push((a, t)) } } } return v }
            let w = p == 8;
            let ds = self.secs.iter().find(|s| s.kind == 11);
            for s in self.secs.iter().filter(|s| (s.kind == 4 || s.kind == 9) && s.va != 0) {
                let rela = s.kind == 4;
                let z = if w { 16 } else { 8 } + if rela { p as usize } else { 0 };
                for i in 0..s.len / z {
                    let o = s.off.saturating_add(i * z);
                    let Ok(slot) = self.word(o) else { break };
                    if !within(slot) { continue }
                    let Ok(info) = self.word(o + p as usize) else { break };
                    let sym = if w { (info >> 32) as usize } else { info as usize >> 8 };
                    let t = if sym == 0 { if rela { self.word(o + z - p as usize).unwrap_or(0) } else { self.off(slot).and_then(|o| self.word(o).ok()).unwrap_or(0) } }
                        else { ds.and_then(|d| { let q = d.off + sym * if w { 24 } else { 16 }; (self.u16(q + if w { 6 } else { 14 }).ok()? != 0).then(|| if w { self.u64(q + 8).ok() } else { self.u32(q + 4).ok().map(|x| x as u64) }).flatten() }).unwrap_or(0) };
                    if t != 0 { v.push((slot, t)) }
                }
            }
            if self.secs.iter().any(|s| s.kind == 19) { v.extend(self.fixups().iter().filter(|x| within(x.0)).filter_map(|x| match x.1 { Fix::Ptr(t) => Some((x.0, t)), _ => None })) }
            v.sort_unstable();
            v.dedup();
            v
        })
    }
    /// Functions that only choose which version of themselves this processor should run.
    pub fn choosers(&self) -> Vec<u64> {
        let mut v = vec![];
        if self.format != "ELF" { return v }
        let w = self.arch.ptr() == 8;
        for s in self.secs.iter().filter(|s| s.kind == 2 || s.kind == 11) {
            for i in 0..s.len / if w { 24 } else { 16 } {
                let o = s.off.saturating_add(i * if w { 24 } else { 16 });
                if self.data.get(o + if w { 4 } else { 12 }).is_some_and(|x| x & 15 == 10) && let Ok(a) = if w { self.u64(o + 8) } else { self.u32(o + 4).map(|v| v as u64) } && a != 0 { v.push(a) }
            }
        }
        v
    }
    /// Is there an exported symbol at this address?
    /// Is this a slot of the table of addresses the loader fills in once?
    pub fn in_got(&self, a: u64) -> bool { self.secs.iter().any(|s| s.name.starts_with(".got") && a >= s.va && a - s.va < s.len as u64) }
    /// Names that begin with two underscores, where compilers keep their helper functions.
    pub fn under(&self, a: u64) -> Option<&str> { let thumb = self.arch == Arch::Arm; self.unders.get_or_init(|| { let mut m = HashMap::default(); self.symbols(|n, v, def| if def && n.len() < 80 && n.windows(2).any(|w| w == b"__") { m.insert(if thumb { v & !1 } else { v }, String::from_utf8_lossy(n).into_owned()); }); m }).get(&a).map(|s| s.as_str()) }
    /// Is this outside name a variable of another library rather than a function?
    pub fn outer_data(&self, name: &str) -> bool { self.outer.get_or_init(|| { let mut m = HashSet::default(); if self.format.starts_with("ELF") { self.raw_symbols(|n, _, _, func, def, dy| if !def && dy && !func && !n.is_empty() { m.insert(text(n)); }) } m }).contains(name) }
    /// Where a function that this file both offers to others and calls through its import table really is.
    pub fn own(&self, name: &str) -> Option<u64> { self.owned.get_or_init(|| { let mut m = HashMap::default(); self.raw_symbols(|n, v, _, func, def, dy| if def && dy && func && v != 0 { m.insert(String::from_utf8_lossy(n).into_owned(), v); }); m }).get(name).copied() }
    pub fn syms_dynamic(&self, a: u64) -> bool { self.exports.get_or_init(|| { let mut v = vec![]; self.raw_symbols(|_, x, _, _, def, dy| if def && dy { v.push(x & !((self.arch == Arch::Arm) as u64)) }); v.sort_unstable(); v }).binary_search(&a).is_ok() }
    pub fn has_symbols(&self) -> bool { let mut n = 0; self.raw_symbols(|_, _, _, func, def, dy| n += (func && def && !dy) as usize); n > 0 }
    /// Everything the loader writes, sorted by address.
    pub fn fixups(&self) -> &[(u64, Fix)] { self.fixed.get_or_init(|| self.elf_fixups()) }
    fn elf_fixups(&self) -> Vec<(u64, Fix)> {
        let w = self.arch.ptr() == 8;
        let (abs, slots, rel, pick): (u32, &[u32], u32, u32) = match self.arch { Arch::X64 => (1, &[6, 7], 8, 37), Arch::X86 => (1, &[6, 7], 8, 42), Arch::Arm64 => (257, &[1025, 1026], 1027, 1032), Arch::Arm => (2, &[21, 22], 23, 160), Arch::Riscv64 => (2, &[5], 3, 58), Arch::Riscv32 => (1, &[5], 3, 58), Arch::Mips => (3, &[127, 126, 51], u32::MAX, 128), Arch::Ppc => (1, &[20, 21], 22, 248), Arch::Ppc64 => (38, &[20, 21], 22, 248) };
        let mut syms: Vec<(&[u8], u64, bool, bool)> = vec![];
        let ds = self.secs.iter().find(|s| s.kind == 11);
        if let Some(s) = ds && let Some(st) = self.secs.get(s.link as usize) {
            let z = if w { 24 } else { 16 };
            for i in 0..s.len / z {
                let o = s.off.saturating_add(i * z);
                let g = || -> R<_> { Ok(if w { (self.u32(o)?, self.u64(o + 8)?, self.data[o + 4], self.u16(o + 6)?) } else { (self.u32(o)?, self.u32(o + 4)? as u64, self.data[o + 12], self.u16(o + 14)?) }) };
                let Ok((n, v, info, sh)) = g() else { break };
                syms.push((cstr(&self.data, st.off.saturating_add(n as usize)), if sh != 0 { v } else { 0 }, info & 15 == 10, info >> 4 == 2));
            }
        }
        let bind = |s: &(&[u8], u64, bool, bool), add: u64| if s.2 && s.1 != 0 { Fix::Pick(s.1) } else if s.1 != 0 { Fix::Ptr(s.1.wrapping_add(add)) } else { Fix::Import { name: text(s.0), add, weak: s.3 } };
        let mut v = vec![];
        for s in self.secs.iter().filter(|s| (s.kind == 4 || s.kind == 9) && s.va != 0) {
            let rela = s.kind == 4;
            let z = if w { 16 } else { 8 } + if rela { self.arch.ptr() } else { 0 };
            for i in 0..s.len / z {
                let o = s.off.saturating_add(i * z);
                let g = || -> R<_> { let (a, b) = if w { (self.u64(o)?, self.u64(o + 8)?) } else { (self.u32(o)? as u64, self.u32(o + 4)? as u64) }; Ok((a, if w { (b as u32, (b >> 32) as usize) } else { (b as u32 & 0xff, b as usize >> 8) }, if rela { self.word(o + z - self.arch.ptr())? } else { 0 })) };
                let Ok((slot, (ty, sym), mut add)) = g() else { break };
                if !rela && !slots.contains(&ty) { add = self.off(slot).and_then(|o| self.word(o).ok()).unwrap_or(0) }
                if ty == rel || (self.arch == Arch::Mips && ty == 3 && sym == 0) { v.push((slot, Fix::Ptr(add))) } else if ty == pick { v.push((slot, Fix::Pick(add))) }
                else if (ty == abs || slots.contains(&ty)) && let Some(s) = syms.get(sym) { v.push((slot, bind(s, if ty == abs { add } else { 0 }))) }
            }
        }
        // Compact form (RELR): an address, then bitmaps of the slots after it. Values are in place.
        for s in self.secs.iter().filter(|s| s.kind == 19) {
            let p = self.arch.ptr();
            let mut at = 0u64;
            for i in 0..s.len / p {
                let Ok(x) = self.word(s.off + i * p) else { break };
                let mut add = |a: u64| if let Some(q) = self.off(a).and_then(|o| self.word(o).ok()) { v.push((a, Fix::Ptr(q))) };
                if x & 1 == 0 { add(x); at = x.wrapping_add(p as u64) } else { let n = p as u64 * 8 - 1; for k in 0..n { if x >> (k + 1) & 1 != 0 { add(at.wrapping_add(k * p as u64)) } } at = at.wrapping_add(n * p as u64) }
            }
        }
        // MIPS records its imports by position: the end of the GOT lines up with the end of the symbol table.
        if self.arch == Arch::Mips { let t = self.dynamic(); if let (Some(&got), Some(&local), Some(&first)) = (t.get(&3), t.get(&0x7000_000a), t.get(&0x7000_0013)) { for (k, s) in syms.iter().enumerate().skip(first as usize) { v.push((got + (local + k as u64 - first) * 4, bind(s, 0))) } } }
        v.sort_by_key(|x| x.0);
        v.dedup_by_key(|x| x.0);
        v
    }
    /// The dynamic section, as tag -> value.
    pub fn dynamic(&self) -> BTreeMap<u64, u64> {
        let p = self.arch.ptr();
        let mut m = BTreeMap::new();
        if let Some(s) = self.secs.iter().find(|s| s.kind == 6) { for i in 0..s.len / (2 * p) { if let (Ok(t), Ok(v)) = (self.word(s.off + i * 2 * p), self.word(s.off + i * 2 * p + p)) { if t == 0 { break } m.entry(t).or_insert(v); } } }
        m
    }
    /// Names of what the program gets from other files, and every address each one is reached through.
    pub fn imports(&self) -> &(Vec<String>, HashMap<u64, u32>) {
        self.imps.get_or_init(|| {
            let (mut names, mut ids, mut at): (Vec<String>, HashMap<Cow<str>, u32>, HashMap<u64, u32>) = (vec![], HashMap::default(), HashMap::default());
            // A library may also call its own functions through a stub, as libc does with malloc.
            let mut own: HashMap<u64, String> = HashMap::default();
            if self.format == "ELF" { self.raw_symbols(|n, v, _, _, def, dy| if def && dy && v != 0 && !n.is_empty() { own.entry(v).or_insert_with(|| text(n)); }); }
            let slots: Vec<u64> = self.secs.iter().filter(|s| s.name.starts_with(".got") || s.name == ".toc" || self.arch.ppc() && s.name == ".plt").map(|s| s.va).collect();
            let mut id = |n: String, names: &mut Vec<String>| *ids.entry(Cow::Owned(n.clone())).or_insert_with(|| { names.push(n); names.len() as u32 - 1 });
            for (slot, f) in self.fixups() {
                match f {
                    Fix::Import { name, .. } => { let k = id(name.clone(), &mut names); at.insert(*slot, k); }
                    Fix::Ptr(p) | Fix::Pick(p) if !slots.is_empty() => if let Some(n) = own.get(p) && self.secs.iter().any(|s| (s.name.starts_with(".got") || self.arch.ppc() && s.name == ".plt") && *slot >= s.va && *slot - s.va < s.len as u64) { let k = id(n.clone(), &mut names); at.insert(*slot, k); }
                    _ => {}
                }
            }
            // Import stubs: short pieces of code that jump through one of those slots.
            let mut areas = self.stubs.clone();
            for s in self.secs.iter().filter(|s| s.name.starts_with(".plt") || s.name == ".iplt" || s.name == ".MIPS.stubs") {
                let z = match self.arch { Arch::Arm => 0, _ if s.entry == 8 => 8, _ => 16 };
                areas.push((s.va, s.va + s.len as u64, z));
            }
            let mut stub = vec![];
            if self.arch.ppc() { areas.clear(); isa::ppc_stubs(self, &at, &mut stub); let mut t: Vec<u64> = stub.iter().map(|x| x.0).collect(); t.sort_unstable(); let _ = self.thunks.set(t); }
            for (a, b, z) in areas { isa::stubs(self, a, b, z, &at, &mut stub) }
            if self.format == "PE" { let n = stub.len(); isa::pe_thunks(self, &at, &mut stub); let mut t: Vec<u64> = stub[n..].iter().map(|x| x.0).collect(); t.sort_unstable(); let _ = self.thunks.set(t); }
            at.extend(stub);
            (names, at)
        })
    }
    pub fn is_stub(&self, a: u64) -> bool {
        if self.format == "PE" { self.imports(); let t = self.thunks.get().map_or(&[][..], |t| t); let k = t.partition_point(|x| *x <= a); return k > 0 && a - t[k - 1] < if self.arch.x86() { 6 } else { 12 } }
        if self.arch.ppc() { self.imports(); let t = self.thunks.get().map_or(&[][..], |t| t); let k = t.partition_point(|x| *x <= a); return k > 0 && a - t[k - 1] < 16 }
        self.stubs.iter().any(|s| a >= s.0 && a < s.1) || (self.format == "ELF" && self.secs.iter().any(|s| (s.name.starts_with(".plt") || s.name == ".iplt" || s.name == ".MIPS.stubs") && a >= s.va && a - s.va < s.len as u64)) }
    /// Identity of this exact file: the linker's build ID, or a hash of the contents.
    pub fn id(&self) -> String {
        if let Some(i) = &self.id { return i.clone() }
        if let Some(s) = self.secs.iter().find(|s| s.name == ".note.gnu.build-id") && let Some(b) = self.data.get(s.off.saturating_add(16)..s.off.saturating_add(s.len)) && !b.is_empty() { return b.iter().map(|x| format!("{x:02x}")).collect() }
        format!("{:032x}", crate::print::hash(&self.data))
    }
    pub fn describe(&self) -> String { format!("{} for {}{}", self.format, self.arch.name(), if self.be { " (big-endian)" } else { "" }) }
}

fn fde_enc(d: &[u8], cie: usize) -> Option<u8> {
    let mut p = cie + 9;
    let aug = p;
    while *d.get(p)? != 0 { p += 1 }
    let a = &d[aug..p];
    p += 1;
    let skip = |p: &mut usize| -> Option<()> { while *d.get(*p)? & 0x80 != 0 { *p += 1 } *p += 1; Some(()) };
    skip(&mut p)?; skip(&mut p)?; skip(&mut p)?; // alignments, return register
    if a.first() != Some(&b'z') { return Some(0) }
    skip(&mut p)?;
    for c in &a[1..] { match c { b'R' => return d.get(p).copied(), b'P' => { let e = *d.get(p)?; p += 1 + match e & 0x0f { 0x02 | 0x0a => 2, 0x03 | 0x0b => 4, _ => 8 } } b'L' => p += 1, _ => {} } }
    Some(0)
}

fn elf(data: Data) -> R<Elf> {
    let d = &data[..];
    if d.len() < 52 { return Err("the file ends early".into()) }
    let (w, be) = (d[4] == 2, d[5] == 2);
    let h16 = |o: usize| -> R<u16> { let b = rd(d, o)?; Ok(if be { u16::from_be_bytes(b) } else { u16::from_le_bytes(b) }) };
    let h32 = |o: usize| -> R<u32> { let b = rd(d, o)?; Ok(if be { u32::from_be_bytes(b) } else { u32::from_le_bytes(b) }) };
    let hw = |o: usize| -> R<u64> { if w { let b = rd(d, o)?; Ok(if be { u64::from_be_bytes(b) } else { u64::from_le_bytes(b) }) } else { Ok(h32(o)? as u64) } };
    let m = h16(18)?;
    let arch = match (m, w, be) { (62, true, false) => Arch::X64, (3, false, false) => Arch::X86, (183, true, false) => Arch::Arm64, (40, false, false) => Arch::Arm, (243, true, false) => Arch::Riscv64, (243, false, false) => Arch::Riscv32, (8, false, _) => Arch::Mips, (20, false, true) => Arch::Ppc, (21, true, _) => Arch::Ppc64,
        _ => return Err(format!("this ELF file is for {}, which ERE does not disassemble yet", match m { 8 => "64-bit MIPS", 20 => "PowerPC", 21 => "PowerPC 64", 22 => "IBM Z", 2 | 43 => "SPARC", 40 => "big-endian ARM", 42 => "SuperH", 94 => "Xtensa", 83 => "AVR", 190 => "NVIDIA CUDA", 224 => "AMD GPU", 247 => "eBPF", 258 => "LoongArch", 4 => "Motorola 68k", x => return Err(format!("this ELF file is for processor type {x}, which ERE does not disassemble yet")) })) };
    let etype = h16(16)?;
    let mut p = Parts { pie: etype != 2, be, entry: hw(24)?, ..Default::default() };
    p.machine_word = h32(if w { 48 } else { 36 })?;
    let (phoff, shoff) = if w { (hw(32)? as usize, hw(40)? as usize) } else { (hw(28)? as usize, hw(32)? as usize) };
    let t = if w { 54 } else { 42 };
    let (phsz, phn, shsz, shn, shstr) = (h16(t)? as usize, h16(t + 2)? as usize, h16(t + 4)? as usize, h16(t + 6)? as usize, h16(t + 8)? as usize);
    let (mut eh, mut dynseg, mut exidx) = (None, None, None);
    for i in 0..phn {
        let q = phoff.saturating_add(i * phsz);
        let ty = h32(q)?;
        let (fl, off, va, fsz, msz) = if w { (h32(q + 4)?, hw(q + 8)? as usize, hw(q + 16)?, hw(q + 32)? as usize, hw(q + 40)?) } else { (h32(q + 24)?, h32(q + 4)? as usize, h32(q + 8)? as u64, h32(q + 16)? as usize, h32(q + 20)? as u64) };
        // Keep what a cut-off file still holds.
        let have = fsz.min(d.len().saturating_sub(off));
        if ty == 1 && have > 0 && va < 1 << 63 { if have < fsz { p.notes.push("the file is cut short: part of the program is missing".into()) } p.segs.push(Seg { va, off, len: have, mem: msz.max(have as u64).min(1 << 40), exec: fl & 1 != 0 }) }
        if ty == 0x6474_e550 { eh = Some((va, off)) }
        if ty == 2 { dynseg = Some((va, off, fsz)) }
        if ty == 0x7000_0001 && arch == Arch::Arm { exidx = Some((va, off, fsz)) }
    }
    if shoff != 0 && shn > 0 && shstr < shn && shsz >= if w { 64 } else { 40 } {
        let f = |s: usize| -> R<(u32, u32, u64, usize, usize, u32, u64)> { Ok(if w { (h32(s)?, h32(s + 4)?, hw(s + 16)?, hw(s + 24)? as usize, hw(s + 32)? as usize, h32(s + 40)?, hw(s + 56)?) } else { (h32(s)?, h32(s + 4)?, hw(s + 12)?, hw(s + 16)? as usize, hw(s + 20)? as usize, h32(s + 24)?, hw(s + 36)?) }) };
        if let Ok(st) = f(shoff.saturating_add(shstr * shsz)) {
            for i in 0..shn {
                // Packers and copy protection damage this table; the program itself does not need it.
                let Ok((n, kind, va, off, len, link, entry)) = f(shoff.saturating_add(i * shsz)) else { break };
                p.secs.push(Sec { name: text(cstr(d, st.3.saturating_add(n as usize))), va, off, len: if kind == 8 { len } else { len.min(d.len().saturating_sub(off)) }, kind, link, entry });
            }
        }
    }
    if etype == 1 { return crate::object::link(data, arch, p) }
    // Without a section table, the loader's own table still says where the symbols are.
    if !p.secs.iter().any(|s| s.kind == 11) && let Some((va, off, len)) = dynseg {
        let z = if w { 16 } else { 8 };
        let tags: HashMap<u64, u64> = (0..len / z).map_while(|i| Some((hw(off + i * z).ok()?, hw(off + i * z + z / 2).ok()?))).take_while(|x| x.0 != 0).collect();
        let find = |va: u64| p.segs.iter().find(|s| va >= s.va && va - s.va < s.len as u64).map(|s| s.off + (va - s.va) as usize);
        let first = p.secs.len() as u32;
        let mut add = |name: &str, kind: u32, va: Option<&u64>, len: u64, link: u32| if let Some(&a) = va && let Some(o) = find(a) { p.secs.push(Sec { name: name.into(), va: a, off: o, len: (len as usize).min(d.len() - o), kind, link, entry: 0 }) };
        if let (Some(&sy), Some(&st)) = (tags.get(&6), tags.get(&5)) && find(sy).is_some() && find(st).is_some() {
            let n = if st > sy { st - sy } else { 1 << 16 };
            add(".dynstr", 3, Some(&st), tags.get(&10).copied().unwrap_or(0), 0);
            add(".dynsym", 11, Some(&sy), n, first);
            add(".rela.dyn", 4, tags.get(&7), tags.get(&8).copied().unwrap_or(0), 0);
            add(".rel.dyn", 9, tags.get(&17), tags.get(&18).copied().unwrap_or(0), 0);
            add(".rela.plt", if tags.get(&20) == Some(&17) { 9 } else { 4 }, tags.get(&23), tags.get(&2).copied().unwrap_or(0), 0);
            add(".relr.dyn", 19, tags.get(&36), tags.get(&35).copied().unwrap_or(0), 0);
        }
        add(".dynamic", 6, Some(&va), len as u64, 0);
    }
    if let Some((va, o)) = eh.or_else(|| p.secs.iter().find(|s| s.name == ".eh_frame_hdr").map(|s| (s.va, s.off))) && d.get(o..o.saturating_add(4)).is_some_and(|h| h[0] == 1 && h[2] == 3 && h[3] == 0x3b) && let Ok(n) = h32(o + 8) {
        let n = (n as usize).min(d.len().saturating_sub(o + 12) / 8);
        if n > 0 { p.eh = Some((va, o + 12, n)) }
    }
    if let Some((va, off, len)) = exidx {
        p.listed = true;
        for i in 0..len / 8 { if let Ok(x) = h32(off + i * 8) { p.starts.push(((va + i as u64 * 8).wrapping_add(((x << 1) as i32 >> 1) as i64 as u64) & 0xffff_ffff, 0)) } } }
    if arch == Arch::X86 { p.got = p.secs.iter().find(|s| s.name == ".got.plt").or_else(|| p.secs.iter().find(|s| s.name == ".got")).map_or(0, |s| s.va) }
    Elf::build(data, "ELF", arch, p)
}
