//! Runs a function from the file in an interpreter. Nothing here ever executes on the real CPU,
//! touches a real file or makes a system call: memory, heap and library calls are all simulated.
//! Anything it does not model stops the run with a reason; it never guesses a result.
use crate::{elf::{Arch, Elf, Fix}, ir::{self, Bits, E, Reg, S, To, Vo, B}, lift};
use iced_x86::{ConditionCode as CC, Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic as M, OpKind, Register as R};
use std::{rc::Rc};
use crate::fast::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq)]
pub enum Stop { Returned, Fault(u64, u64), Unsupported(String), Ended(String), TooLong }
impl Stop {
    pub fn text(&self) -> String {
        match self {
            Stop::Returned => "returned".into(),
            Stop::Fault(ip, a) if *a < 4096 => format!("used a null pointer at {ip:#x}"),
            Stop::Fault(ip, a) => format!("accessed memory it does not own ({a:#x}) at {ip:#x}"),
            Stop::Unsupported(s) => format!("not simulated: {s}"),
            Stop::Ended(s) => format!("ended the program by calling {s}"),
            Stop::TooLong => "ran too long".into(),
        }
    }
}
type X<T> = Result<T, Stop>;

const PAGE: u64 = 4096;
const STACK_LEN: u64 = 1 << 20;
/// Where simulated things live. 32-bit programs need them inside four gigabytes.
struct Places { imports: u64, ret: u64, stack: u64, tls: u64, heap: u64, pick: u64, globals: u64 }
const WIDE: Places = Places { imports: 0x7000_0000_0000, ret: 0x7100_0000_0000, stack: 0x7ffd_0000_0000, tls: 0x5000_0000_0000, heap: 0x6000_0000_0000, pick: 0x7200_0000_0000, globals: 0x7300_0000_0000 };
const NARROW: Places = Places { imports: 0xf000_0000, ret: 0xf100_0000, stack: 0xe800_0000, tls: 0xc000_0000, heap: 0xc800_0000, pick: 0xf200_0000, globals: 0xf300_0000 };

/// How functions receive arguments and give back results.
pub struct Abi { gp: &'static [usize], fp: &'static [usize], pub ret: usize, pub fret: usize, pub sp: usize, lr: usize, scratch: &'static [usize], /** Where stack arguments start, seen from inside the function. */ above: u64, /** Floats of a variable-argument call go in float registers. */ vfp: bool }
const STACKED: usize = 99;
fn abi(e: &Elf) -> Abi {
    match e.arch {
        Arch::X64 if e.format == "PE" => Abi { gp: &[1, 2, 8, 9], fp: &[0, 1, 2, 3], ret: 0, fret: 0, sp: 4, lr: STACKED, scratch: &[1, 2, 8, 9, 10, 11], above: 40, vfp: false },
        Arch::X64 => Abi { gp: &[7, 6, 2, 1, 8, 9], fp: &[0, 1, 2, 3, 4, 5, 6, 7], ret: 0, fret: 0, sp: 4, lr: STACKED, scratch: &[1, 2, 6, 7, 8, 9, 10, 11], above: 8, vfp: true },
        Arch::X86 => Abi { gp: &[], fp: &[], ret: 0, fret: 0, sp: 4, lr: STACKED, scratch: &[1, 2], above: 4, vfp: false },
        Arch::Arm64 => Abi { gp: &[0, 1, 2, 3, 4, 5, 6, 7], fp: &[0, 1, 2, 3, 4, 5, 6, 7], ret: 0, fret: 0, sp: 31, lr: 30, scratch: &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], above: 0, vfp: e.format == "ELF" },
        Arch::Riscv64 | Arch::Riscv32 => Abi { gp: &[10, 11, 12, 13, 14, 15, 16, 17], fp: &[10, 11, 12, 13, 14, 15, 16, 17], ret: 10, fret: 10, sp: 2, lr: 1, scratch: &[5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31], above: 0, vfp: false },
        Arch::Arm => Abi { gp: &[0, 1, 2, 3], fp: &[0, 1, 2, 3, 4, 5, 6, 7], ret: 0, fret: 0, sp: 13, lr: 14, scratch: &[1, 2, 3, 12], above: 0, vfp: false },
        Arch::Ppc | Arch::Ppc64 => Abi { gp: &[3, 4, 5, 6, 7, 8, 9, 10], fp: &[1, 2, 3, 4, 5, 6, 7, 8], ret: 3, fret: 1, sp: 1, lr: crate::ppc::LR as usize, scratch: &[4, 5, 6, 7, 8, 9, 10, 11, 12], above: if e.arch == Arch::Ppc { 8 } else { 96 }, vfp: true },
        Arch::Mips => Abi { gp: &[4, 5, 6, 7], fp: &[12, 14], ret: 2, fret: 0, sp: 29, lr: 31, scratch: &[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25], above: 16, vfp: false },
    }
}
/// One argument: a number that fits a register, one of eight bytes, a float, a double.
#[derive(Clone, Copy, Debug)]
pub enum Av { Int(u64), Wide(u64), F(u64), D(u64) }

/// Library functions `Emu::library` simulates.
pub const MATH: [&str; 25] = ["sqrt", "floor", "ceil", "trunc", "rint", "nearbyint", "round", "fabs", "exp", "log", "log2", "log10", "sin", "cos", "tan", "atan", "asin", "acos", "pow", "fmod", "atan2", "hypot", "fmin", "fmax", "copysign"];
const LIBRARY: &[&str] = &["__memcpy_chk", "__memmove_chk", "__memset_chk", "__strncpy_chk", "__stpncpy_chk", "__strcpy_chk", "__stpcpy_chk", "__strcat_chk"];

/// What the loader would have in memory: shared by every run of the same file.
pub struct Image<'a> { /** Below this lie only the file's headers. */ pub low: u64, pub e: &'a Elf, fix: Vec<(u64, u64)>, names: Vec<String>, picks: Vec<u64>, resolvers: HashSet<u64>, win: bool, at: &'static Places, pub abi: Abi, narrow: bool, gp: u64, /** Run x86-64 through the common language too: a check on that translation. */ common: bool }
impl<'a> Image<'a> {
    pub fn new(e: &'a Elf) -> Result<Self, String> {
        let narrow = e.arch.ptr() == 4;
        let places = if narrow { &NARROW } else { &WIDE };
        if let Some(n) = e.notes.iter().find(|n| n.contains("encrypted")) { return Err(n.clone()) }
        let mut names: Vec<String> = vec![];
        let mut picks = vec![];
        let mut at: HashMap<&str, u64> = HashMap::default();
        let mut fix = vec![];
        let mut resolvers: HashSet<u64> = e.choosers().into_iter().collect();
        for (slot, f) in e.fixups() {
            let to = match f {
                Fix::Ptr(p) => *p,
                // A function that chooses its version by CPU type is resolved when first used.
                Fix::Pick(p) => { picks.push(*p); resolvers.insert(*p); places.pick + (picks.len() as u64 - 1) * 16 }
                Fix::Import { name, .. } if matches!(name.as_str(), "_rtld_global_ro" | "_rtld_global" | "__stack_chk_guard") => places.globals,
                // The C library's variables: all zero.
                Fix::Import { name, add, .. } if let Some(k) = ["stdin", "stdout", "stderr", "environ", "__environ", "optarg", "optind", "opterr", "optopt", "program_invocation_name", "program_invocation_short_name", "timezone", "daylight", "tzname", "in6addr_any", "in6addr_loopback", "h_errno", "signgam", "__progname"].iter().position(|v| v == name) => places.globals + 0x4000 + k as u64 * 64 + *add,
                // An optional function nobody supplies is a null pointer, and code tests for that.
                Fix::Import { name, weak: true, .. } if !LIBRARY.contains(&name.as_str()) => 0,
                Fix::Import { name, add, .. } => at.entry(name).or_insert_with(|| { names.push(name.clone()); places.imports + (names.len() as u64 - 1) * 16 }).wrapping_add(*add),
            };
            fix.push((*slot, to));
        }
        Ok(Image { low: if e.pie { let load = |n: &str| [".note", ".gnu.", ".dyn", ".rel", ".hash", ".interp"].iter().any(|p| n.starts_with(p)); e.secs.iter().filter(|s| s.va > 0 && !load(&s.name)).map(|s| s.va).min().unwrap_or(0) } else { 0 }, e, fix, names, picks, resolvers, win: e.format == "PE", at: places, abi: abi(e), narrow, gp: crate::isa::global_pointer(e).unwrap_or(0), common: std::env::var_os("SQETCH_COMMON").is_some() })
    }
}

pub struct Emu<'a> {
    /// 32-bit x86: how the function called from outside takes its arguments, as in `cgen::Shape`.
    pub quick: (u8, usize, bool),
    /// Arguments in registers the system's rules do not use, as in `cgen::Shape`.
    pub odd: (u64, usize, u16),
    im: &'a Image<'a>,
    pages: HashMap<u64, Box<[u8; 4096]>>,
    blocks: HashMap<u64, Rc<Vec<Instruction>>>,
    pub r: [u64; 32],
    pub x: [u128; 64],
    /// For processors run through the common language: scratch, a scratch vector, condition codes, code.
    t: [u64; 112], tv: u128, fl: [Bits; 8], code: HashMap<u64, Rc<Vec<lift::Step>>>,
    cf: bool, zf: bool, sf: bool, of: bool, pf: bool, df: bool,
    ip: u64,
    heap: u64,
    sizes: HashMap<u64, u64>,
    fill: u8,
    pub out: Vec<u8>,
    pub steps: u64,
    pub limit: u64,
    pub edges: HashSet<u64>,
    pub starts: HashSet<u64>,
    /// Values the code compared, for steering inputs towards new branches.
    pub seen: Vec<(u64, u64)>,
    pub calls: HashSet<String>,
    ctype: u64,
    chosen: HashMap<u64, u64>,
    /// Pages of the program's own global data that a run changed.
    pub globals: HashSet<u64>,
    /// When set: every address read last, with what was there; reads of the program's own data are kept apart.
    pub watch: Option<Watch>,
    /// Where `format` takes its arguments from, if not from the call itself.
    va: u64,
}
#[derive(Default)]
pub struct Watch { pub loads: Vec<(u64, u64)>, pub file: HashSet<u64>, /** Writes to memory both versions share: which instruction, where, what. */ pub writes: Vec<(u64, u64, u64)> }

fn mask(n: usize) -> u64 { if n >= 8 { u64::MAX } else { (1 << (n * 8)) - 1 } }
fn sx(v: u64, n: usize) -> i64 { let s = 64 - n * 8; if n >= 8 { v as i64 } else { ((v << s) as i64) >> s } }
fn top(v: u64, n: usize) -> bool { v >> (n * 8 - 1) & 1 != 0 }
fn l8(a: u128) -> [u8; 16] { a.to_le_bytes() }
fn f8(a: [u8; 16]) -> u128 { u128::from_le_bytes(a) }
fn map<const N: usize>(a: u128, b: u128, f: impl Fn(u64, u64) -> u64) -> u128 {
    let bits = N * 8;
    let m = if N == 8 { u64::MAX as u128 } else { (1u128 << bits) - 1 };
    (0..16 / N).fold(0, |o, k| o | ((f((a >> (k * bits) & m) as u64, (b >> (k * bits) & m) as u64) as u128 & m) << (k * bits)))
}
fn mapf(a: u128, b: u128, f: impl Fn(f32, f32) -> f32) -> u128 { map::<4>(a, b, |x, y| f(f32::from_bits(x as u32), f32::from_bits(y as u32)).to_bits() as u64) }
fn mapd(a: u128, b: u128, f: impl Fn(f64, f64) -> f64) -> u128 { map::<8>(a, b, |x, y| f(f64::from_bits(x), f64::from_bits(y)).to_bits()) }
fn sat(v: i64, lo: i64, hi: i64) -> u64 { v.clamp(lo, hi) as u64 }

impl<'a> Emu<'a> {
    pub fn new(im: &'a Image<'a>) -> Self {
        Emu { quick: (0, 0, false), odd: (0, 0, 0), im, pages: HashMap::default(), blocks: HashMap::default(), r: [0; 32], x: [0; 64], t: [0; 112], tv: 0, fl: [Bits::default(); 8], code: HashMap::default(), cf: false, zf: false, sf: false, of: false, pf: false, df: false, ip: 0, heap: 0, sizes: HashMap::default(), fill: 0, out: vec![], steps: 0, limit: 2_000_000, edges: HashSet::default(), starts: HashSet::default(), seen: vec![], calls: HashSet::default(), ctype: 0, chosen: HashMap::default(), globals: HashSet::default(), watch: None, va: 0 }
    }
    /// Fresh memory and registers. `fill` is what uninitialised memory holds and also shifts the heap, so two
    /// runs with different values expose a result that depends on either.
    /// Does this look like an address rather than a number?
    /// The function outside the program that this address stands for.
    pub fn import(&self, a: u64) -> Option<&str> { let k = a.checked_sub(self.im.at.imports)?; if k % 16 == 0 { self.im.names.get((k / 16) as usize).map(|s| s.as_str()) } else { None } }
    pub fn on_stack(&self, a: u64) -> bool { a >= self.im.at.stack && a < self.im.at.stack + STACK_LEN }
    pub fn is_inside(&mut self, a: u64) -> bool { a > 0xffff && self.bytes(a, 1).is_ok() }
    pub fn reset(&mut self, fill: u8) {
        self.pages.clear();
        self.r = [fill as u64 * 0x0101_0101_0101_0101 & if self.im.narrow { 0xffff_ffff } else { u64::MAX }; 32];
        self.x = [u128::from_le_bytes([fill; 16]); 64];
        self.df = false; self.t[crate::x86::CW as usize - 96] = 0x37f;
        self.fl = [Bits { v: Some(false), ..Bits::default() }; 8];
        self.heap = self.im.at.heap + fill as u64 * 0x10_0000;
        self.sizes.clear();
        self.fill = fill;
        self.out.clear();
        self.steps = 0;
        self.seen.clear();
        self.ctype = 0;
        self.r[self.im.abi.sp] = self.im.at.stack + STACK_LEN - 4096;
        self.t[15] = self.im.at.tls + PAGE;
        if matches!(self.im.e.arch, Arch::Riscv64 | Arch::Riscv32) { self.r[3] = self.im.gp; self.r[4] = self.im.at.tls + PAGE }
        // PowerPC's thread pointer sits well past the data it finds.
        if self.im.e.arch.ppc() { self.r[if self.im.narrow { 2 } else { 13 }] = self.im.at.tls + PAGE + 0x7000 }
        if self.im.narrow { for k in 0..2 { self.pages.insert(self.im.at.tls / PAGE + k, Box::new([0; 4096])); } return }
        for k in 0..2 { self.pages.insert(self.im.at.tls / PAGE + k, Box::new([0; 4096])); }
        let _ = self.write(self.im.at.tls + 0x808, 8, self.im.at.stack + STACK_LEN).and_then(|_| self.write(self.im.at.tls + 0x810, 8, self.im.at.stack)).and_then(|_| self.write(self.im.at.tls + 0x830, 8, self.im.at.tls + 0x800));
        let _ = self.write(self.im.at.tls + PAGE, 8, self.im.at.tls + PAGE).and_then(|_| self.write(self.im.at.tls + PAGE + 0x28, 8, 0x5ec2_e7ca_4a21_3300));
    }

    // Memory ------------------------------------------------------------------------------------
    fn page(&mut self, a: u64) -> X<&mut [u8; 4096]> {
        let n = a / PAGE;
        if !self.pages.contains_key(&n) {
            let base = n * PAGE;
            let mut p = Box::new([0u8; 4096]);
            if a >= self.im.at.stack && a < self.im.at.stack + STACK_LEN { p.fill(self.fill) } else if (self.im.at.globals..self.im.at.globals + 65536).contains(&a) {} else {
                let mut any = false;
                for s in &self.im.e.segs {
                    let (lo, hi) = (s.va.max(base), (s.va + s.len as u64).min(base + PAGE));
                    if lo < hi { let o = s.off + (lo - s.va) as usize; p[(lo - base) as usize..(hi - base) as usize].copy_from_slice(&self.im.e.data[o..o + (hi - lo) as usize]); }
                    any |= base + PAGE > s.va / PAGE * PAGE && base < s.va + s.mem;
                }
                if !any { return Err(Stop::Fault(self.ip, a)) }
                let f = &self.im.fix;
                for (slot, v) in &f[f.partition_point(|x| x.0 + 7 < base)..f.partition_point(|x| x.0 < base + PAGE)] {
                    let n = if self.im.narrow { 4 } else { 8 }; let mut by = v.to_le_bytes(); if self.im.e.be { by[..n].reverse() }
                    for (k, b) in by[..n].iter().enumerate() { let q = slot + k as u64; if q >= base && q < base + PAGE { p[(q - base) as usize] = *b } }
                }
            }
            self.pages.insert(n, p);
        }
        Ok(self.pages.get_mut(&n).unwrap())
    }
    pub fn read_n(&mut self, a: u64, buf: &mut [u8]) -> X<()> {
        // The very start holds the file's own headers: code that reads it follows a null or tiny pointer.
        if a < self.im.low { return Err(Stop::Fault(self.ip, a)) }
        let mut k = 0;
        while k < buf.len() {
            let q = a.wrapping_add(k as u64);
            let o = (q % PAGE) as usize;
            let n = (4096 - o).min(buf.len() - k);
            buf[k..k + n].copy_from_slice(&self.page(q)?[o..o + n]);
            k += n;
        }
        if let Some(w) = &mut self.watch && buf.len() <= 64 {
            if a < self.im.at.tls { if (!self.im.e.is_code(a) || a.abs_diff(self.ip) > 8192) && w.file.len() < 4096 { w.file.insert(a); } }
            else { let z = self.im.e.arch.ptr(); if w.loads.len() > 4096 { w.loads.drain(..2048); } for (i, c) in buf.chunks_exact(z).enumerate() { let v = c.iter().enumerate().fold(0u64, |s, (k, b)| s | (*b as u64) << (8 * if self.im.e.be { z - 1 - k } else { k })); w.loads.push((a + (i * z) as u64, v)); } }
        }
        Ok(())
    }
    pub fn write_n(&mut self, a: u64, buf: &[u8]) -> X<()> {
        let mut k = 0;
        if a < self.im.at.tls { self.globals.insert(a / PAGE); if let Some(w) = &mut self.watch && w.file.len() < 4096 { w.file.insert(a); if w.writes.len() < 1 << 20 { w.writes.push((self.ip, 0, buf.iter().rev().take(8).fold(0, |s, x| s << 8 | *x as u64))) } } }
        else if (self.im.at.heap..self.im.at.imports).contains(&a) && let Some(w) = &mut self.watch && w.writes.len() < 1 << 20 { w.writes.push((self.ip, a, buf.iter().rev().take(8).fold(0, |s, x| s << 8 | *x as u64))) }
        while k < buf.len() {
            let q = a.wrapping_add(k as u64);
            let o = (q % PAGE) as usize;
            let n = (4096 - o).min(buf.len() - k);
            self.page(q)?[o..o + n].copy_from_slice(&buf[k..k + n]);
            k += n;
        }
        Ok(())
    }
    pub fn read(&mut self, a: u64, n: usize) -> X<u64> { let mut b = [0; 8]; self.read_n(a, &mut b[..n])?; if self.im.e.be { b[..n].reverse() } Ok(u64::from_le_bytes(b)) }
    pub fn write(&mut self, a: u64, n: usize, v: u64) -> X<()> { let mut b = v.to_le_bytes(); if self.im.e.be { b[..n].reverse() } self.write_n(a, &b[..n]) }
    fn ptr(&self) -> usize { if self.im.narrow { 4 } else { 8 } }
    fn read16(&mut self, a: u64) -> X<u128> { let mut b = [0; 16]; self.read_n(a, &mut b)?; Ok(u128::from_le_bytes(b)) }
    pub fn bytes(&mut self, a: u64, n: u64) -> X<Vec<u8>> {
        if n > 1 << 24 { return Err(Stop::Fault(self.ip, a.wrapping_add(n))) }
        let mut b = vec![0; n as usize];
        self.read_n(a, &mut b)?;
        Ok(b)
    }
    pub fn cstr(&mut self, a: u64) -> X<Vec<u8>> {
        if a < self.im.at.tls && let Some(w) = &mut self.watch { w.file.insert(a); }
        let mut v = vec![];
        loop {
            let o = ((a + v.len() as u64) % PAGE) as usize;
            let p = &self.page(a + v.len() as u64)?[o..];
            match memchr::memchr(0, p) { Some(k) => { v.extend_from_slice(&p[..k]); return Ok(v) } None => v.extend_from_slice(p) }
            if v.len() > 1 << 24 { return Err(Stop::TooLong) }
        }
    }
    /// Memory whose end sits against an unmapped page, so running past it is caught.
    pub fn alloc(&mut self, n: u64) -> X<u64> {
        if n > 1 << 26 || self.sizes.len() > 20_000 { return Err(Stop::Unsupported("very large allocation".into())) }
        let pages = (n + 15) / PAGE + 1;
        for k in 0..pages { self.pages.insert(self.heap / PAGE + k, Box::new([self.fill; 4096])); }
        let a = self.heap + pages * PAGE - (n + 15) / 16 * 16;
        self.heap += (pages + 1) * PAGE;
        self.sizes.insert(a, n);
        Ok(a)
    }
    pub fn put(&mut self, b: &[u8]) -> X<u64> { let a = self.place(b.len() as u64)?; self.write_n(a, b)?; Ok(a) }
    /// Like `alloc`, but the end is exact rather than rounded to 16.
    pub fn place(&mut self, n: u64) -> X<u64> {
        let a = self.alloc(n)?;
        let e = (a + n + 15) / 16 * 16;
        let b = e.max(a + n) - n;
        self.sizes.remove(&a);
        self.sizes.insert(b, n);
        Ok(b)
    }

    // Registers and operands ----------------------------------------------------------------------
    fn reg(&self, r: R) -> u64 {
        let f = self.r[r.full_register().number()];
        match r { R::AH | R::BH | R::CH | R::DH => f >> 8 & 0xff, _ => f & mask(r.size()) }
    }
    fn set(&mut self, r: R, v: u64) {
        let f = &mut self.r[r.full_register().number()];
        *f = match (r, r.size()) {
            (R::AH | R::BH | R::CH | R::DH, _) => *f & !0xff00 | (v & 0xff) << 8,
            (_, 8) => v,
            (_, 4) => v & 0xffff_ffff,
            (_, n) => *f & !mask(n) | v & mask(n),
        };
    }
    fn ea(&self, i: &Instruction) -> u64 {
        let mut a = i.memory_displacement64();
        let (b, x) = (i.memory_base(), i.memory_index());
        if b != R::None && b != R::RIP && b != R::EIP { a = a.wrapping_add(self.reg(b)) }
        if x != R::None { a = a.wrapping_add(self.reg(x).wrapping_mul(i.memory_index_scale() as u64)) }
        if b.size() == 4 || x.size() == 4 { a &= 0xffff_ffff }
        if i.memory_segment() == R::FS && !self.im.win { a = a.wrapping_add(self.im.at.tls + PAGE) }
        // Windows keeps a thread's stack limits here; nothing else in it is simulated.
        if i.memory_segment() == R::GS { a = if self.im.win && a < 0x38 { a + self.im.at.tls + 0x800 } else { 0 } }
        a
    }
    fn size(&self, i: &Instruction, k: u32) -> usize {
        match i.op_kind(k) { OpKind::Register => i.op_register(k).size(), OpKind::Memory => i.memory_size().size().max(1), _ => 8 }
    }
    fn get(&mut self, i: &Instruction, k: u32) -> X<u64> {
        match i.op_kind(k) {
            OpKind::Register => { let r = i.op_register(k); Ok(if r.is_xmm() { self.x[r.number()] as u64 } else { self.reg(r) }) }
            OpKind::Memory => { let a = self.ea(i); let n = self.size(i, k).min(8); self.read(a, n) }
            _ => Ok(i.immediate(k)),
        }
    }
    fn put_op(&mut self, i: &Instruction, k: u32, v: u64) -> X<()> {
        if i.op_kind(k) == OpKind::Register { self.set(i.op_register(k), v); Ok(()) } else { let a = self.ea(i); let n = self.size(i, k).min(8); self.write(a, n, v) }
    }
    fn getx(&mut self, i: &Instruction, k: u32) -> X<u128> {
        match i.op_kind(k) {
            OpKind::Register => { let r = i.op_register(k); if r.is_xmm() { Ok(self.x[r.number()]) } else if r.is_gpr() { Ok(self.reg(r) as u128) } else { Err(self.no(i)) } }
            OpKind::Memory => { let a = self.ea(i); let n = self.size(i, k); if n >= 16 { self.read16(a) } else { Ok(self.read(a, n)? as u128) } }
            _ => Ok(i.immediate(k) as u128),
        }
    }
    fn no(&self, i: &Instruction) -> Stop { Stop::Unsupported(format!("instruction {:?} at {:#x}", i.mnemonic(), i.ip())) }

    // Flags ---------------------------------------------------------------------------------------
    fn szp(&mut self, v: u64, n: usize) { let v = v & mask(n); self.zf = v == 0; self.sf = top(v, n); self.pf = (v as u8).count_ones() % 2 == 0 }
    fn add(&mut self, a: u64, b: u64, c: bool, n: usize) -> u64 {
        let (a, b) = (a & mask(n), b & mask(n));
        let w = a as u128 + b as u128 + c as u128;
        let v = w as u64 & mask(n);
        self.cf = w >> (n * 8) != 0;
        self.of = top((a ^ v) & (b ^ v), n);
        self.szp(v, n);
        v
    }
    fn sub(&mut self, a: u64, b: u64, c: bool, n: usize) -> u64 {
        let (a, b) = (a & mask(n), b & mask(n));
        let v = a.wrapping_sub(b).wrapping_sub(c as u64) & mask(n);
        self.cf = (a as u128) < b as u128 + c as u128;
        self.of = top((a ^ b) & (a ^ v), n);
        self.szp(v, n);
        v
    }
    fn logic(&mut self, v: u64, n: usize) -> u64 { self.cf = false; self.of = false; self.szp(v, n); v & mask(n) }
    fn cond(&self, c: CC) -> bool {
        match c {
            CC::o => self.of, CC::no => !self.of, CC::b => self.cf, CC::ae => !self.cf, CC::e => self.zf, CC::ne => !self.zf,
            CC::be => self.cf || self.zf, CC::a => !self.cf && !self.zf, CC::s => self.sf, CC::ns => !self.sf, CC::p => self.pf, CC::np => !self.pf,
            CC::l => self.sf != self.of, CC::ge => self.sf == self.of, CC::le => self.zf || self.sf != self.of, CC::g => !self.zf && self.sf == self.of, _ => true,
        }
    }
    fn fcmp(&mut self, a: f64, b: f64) { let u = a.is_nan() || b.is_nan(); self.zf = u || a == b; self.pf = u; self.cf = u || a < b; self.of = false; self.sf = false }

    // Running -------------------------------------------------------------------------------------
    pub fn call(&mut self, f: u64, args: &[Av]) -> Stop {
        if let Err(e) = self.place_args(args).and_then(|_| self.enter(f)) { return e }
        if self.im.resolvers.contains(&f) { match self.choose(f) { Ok(t) => self.ip = t, Err(e) => return e } }
        loop { match self.block() { Ok(true) => return Stop::Returned, Ok(false) => {} Err(e) => return e } }
    }
    /// Everything but the arguments that a call instruction would do.
    fn enter(&mut self, f: u64) -> X<()> {
        let (sp, ret) = (self.im.abi.sp, self.im.at.ret);
        if self.im.abi.lr == STACKED { let n = self.ptr(); self.r[sp] -= n as u64; let at = self.r[sp]; self.write(at, n, ret)? } else { self.wr(self.im.abi.lr as Reg, ret) }
        if self.im.e.arch == Arch::Mips { self.r[25] = f } else if self.im.e.arch == Arch::Ppc64 { self.r[12] = f }
        self.ip = f;
        Ok(())
    }
    /// A narrow number as a real caller would pass it, with rubbish wherever the callee may not rely on the rest.
    pub fn widen(&self, v: u64, n: usize, signed: bool) -> Av {
        let full = if signed { sx(v, n) as u64 } else { v & mask(n) };
        Av::Int(match self.im.e.arch {
            Arch::Riscv64 => full as u32 as i32 as i64 as u64,
            Arch::Arm64 if self.im.e.format != "Mach-O" && n < 4 => v & mask(n) | (self.fill as u64) << 40 | (self.fill as u64) << 24,
            Arch::Ppc64 => full,
            Arch::X64 | Arch::Arm64 => full & 0xffff_ffff | (self.fill as u64) << 40,
            _ => full,
        })
    }
    /// Put arguments in registers and on the stack the way a compiler would.
    fn place_args(&mut self, args: &[Av]) -> X<()> {
        let (arch, be, n) = (self.im.e.arch, self.im.e.be, self.ptr() as u64);
        let (gp, fp, win) = (self.im.abi.gp, self.im.abi.fp, self.im.win && arch == Arch::X64);
        let (mut g, mut v, mut st) = (0usize, 0usize, vec![0u8; if win { 32 } else if arch == Arch::Mips { 16 } else { 0 }]);
        let head = match arch { Arch::Ppc => 8, Arch::Ppc64 => 96, _ => 0 };
        let push = |st: &mut Vec<u8>, v: u64, w: usize, slot: usize| { while st.len() % slot != 0 { st.push(0) } let mut b = v.to_le_bytes(); let pad = slot.saturating_sub(w); if be { b[..w].reverse(); st.extend(std::iter::repeat_n(0, pad)); st.extend(&b[..w]) } else { st.extend(&b[..w]); st.extend(std::iter::repeat_n(0, pad)) } };
        let hard = arch != Arch::Arm || self.im.e.hard_float();
        let mut single = 0u32; // ARM's float registers taken so far, by halves
        let (gr, nx) = (crate::dec::x86_regs(self.quick.0), self.quick.1.min(args.len())); let last = args.len() - nx;
        // Whole numbers in unusual registers follow the other whole numbers, floats the other floats.
        let mut there: HashMap<usize, usize> = HashMap::default(); { let (m, ints, lone) = self.odd; let gs: Vec<usize> = (0..32).filter(|g| m >> g & 1 != 0).collect(); let pair = |g: usize| arch == Arch::Mips && g % 2 == 1 && m >> (31 + g) & 1 != 0 && lone >> (g / 2) & 1 == 0; let fs: Vec<usize> = (0..32).filter(|g| m >> (32 + g) & 1 != 0 && !pair(*g)).collect(); let ints = ints.min(args.len()); for (k, g) in gs.iter().enumerate() { there.insert(ints - gs.len().min(ints) + k, *g); } let n = args.len(); for (k, g) in fs.iter().enumerate() { there.insert(n - fs.len().min(n) + k, 32 + g); } }
        for (i, a) in args.iter().enumerate() {
            if let Some(q) = there.get(&i) { let (v, d) = match *a { Av::Int(v) | Av::F(v) => (v, false), Av::Wide(v) | Av::D(v) => (v, true) }; if *q < 32 { self.r[*q] = if self.ptr() == 4 { v & 0xffff_ffff } else { v } } else if arch == Arch::Mips { self.x[q - 32] = v as u32 as u128; if d { self.x[q - 31] = (v >> 32) as u128 } } else { self.x[q - 32] = v as u128 } continue }
            if arch == Arch::X86 && let Some(q) = gr.get(i) { self.r[*q as usize] = match *a { Av::Int(v) | Av::F(v) | Av::Wide(v) | Av::D(v) => v & 0xffff_ffff }; continue }
            if arch == Arch::X86 && i >= last { self.x[i - last] = match *a { Av::Int(v) | Av::F(v) | Av::Wide(v) | Av::D(v) => v as u128 }; continue }
            // Where floats are passed as numbers, they are numbers.
            let a = match *a { Av::F(v) if !hard || arch == Arch::X86 => Av::Int(v), Av::D(v) if !hard || arch == Arch::X86 => Av::Wide(v), a => a };
            let a = if let Av::Wide(v) = a && n == 8 { Av::Int(v) } else { a };
            if arch == Arch::Mips { // registers mirror the first four stack slots
                let (v0, w) = match a { Av::Int(v) => (v, 4), Av::F(v) => (v, 4), Av::Wide(v) | Av::D(v) => (v, 8) };
                let mut at = g; if w == 8 { at = (at + 1) & !1 }
                let lead = matches!(a, Av::F(_) | Av::D(_)) && v == g.min(2) && at < 4 && (g == 0 || v == 1);
                let words: Vec<u32> = if w == 4 { vec![v0 as u32] } else if be { vec![(v0 >> 32) as u32, v0 as u32] } else { vec![v0 as u32, (v0 >> 32) as u32] };
                if lead { let r = fp[v]; if w == 4 { self.x[r] = v0 as u128 } else { self.x[r] = (v0 as u32) as u128; self.x[r + 1] = (v0 >> 32) as u128 } v += 1; g = at + words.len(); if v == 1 && g > 2 { g = 2.max(g) } continue }
                v = 9;
                for (k, x) in words.iter().enumerate() { if at + k < 4 { self.r[4 + at + k] = *x as u64 } else { while st.len() < (at + k) * 4 { st.push(0) } push(&mut st, *x as u64, 4, 4) } }
                g = at + words.len();
                continue;
            }
            match a {
                Av::F(x) | Av::D(x) => {
                    let d = matches!(a, Av::D(_));
                    let ix = if win { g } else { v };
                    if arch == Arch::Arm {
                        let need = if d { 2 } else { 1 };
                        match (0..32 / need).map(|k| k * need).find(|k| *k + need <= 16 && single >> k & ((1 << need) - 1) == 0) {
                            Some(k) => { single |= ((1 << need) - 1) << k; let q = (k / 4) as usize; let sh = (k % 4) * 32; let w = if d { u64::MAX as u128 } else { 0xffff_ffff }; self.x[q] = self.x[q] & !(w << sh) | (x as u128 & w) << sh; }
                            None => { single = u32::MAX; push(&mut st, x, if d { 8 } else { 4 }, if d { 8 } else { 4 }) }
                        }
                    } else if ix < fp.len() { let x = if arch.ppc() && !d { (f32::from_bits(x as u32) as f64).to_bits() } else { x }; if arch == Arch::Ppc64 { g += 1 } self.x[fp[ix]] = if matches!(arch, Arch::Riscv64 | Arch::Riscv32) && !d { x as u128 | 0xffff_ffff_0000_0000 } else { x as u128 }; v += 1; if win { if g < 4 { self.r[gp[g]] = x } g += 1 } }
                    else if matches!(arch, Arch::Riscv64) && g < gp.len() { self.r[gp[g]] = x; g += 1 }
                    else { push(&mut st, x, if d { 8 } else { 4 }, if n == 8 { 8 } else if d { 8 } else { 4 }); if win { g += 1 } }
                }
                Av::Wide(x) => {
                    if matches!(arch, Arch::Arm | Arch::Ppc) { g = (g + 1) & !1 }
                    let (lo, hi) = (x & 0xffff_ffff, x >> 32);
                    if g + 1 < gp.len() { let (lo, hi) = if be { (hi, lo) } else { (lo, hi) }; self.r[gp[g]] = lo; self.r[gp[g + 1]] = hi; g += 2 }
                    else if g < gp.len() && arch == Arch::Riscv32 { self.r[gp[g]] = lo; g += 1; push(&mut st, hi, 4, 4) }
                    else { g = gp.len(); push(&mut st, x, 8, if arch == Arch::X86 { 4 } else { 8 }) }
                }
                Av::Int(x) => if g < gp.len() { self.r[gp[g]] = if n == 4 { x & 0xffff_ffff } else { x }; g += 1 } else { push(&mut st, x, n as usize, n as usize); g += 1 },
            }
        }
        if arch == Arch::X64 { self.r[0] = v as u64 }
        let sp = self.im.abi.sp;
        self.r[sp] = (self.r[sp] - if st.is_empty() { 0 } else { 256 + st.len() as u64 }) / 16 * 16;
        let at = self.r[sp] + head;
        if !st.is_empty() { self.write_n(at, &st)? }
        Ok(())
    }
    /// A function's whole-number result.
    pub fn result(&self, wide: bool) -> u64 { let k = self.im.abi.ret; if self.im.narrow && wide { let (a, b) = (self.r[k] & 0xffff_ffff, self.r[k + 1 + (self.im.e.arch == Arch::X86) as usize] & 0xffff_ffff); if self.im.e.be { a << 32 | b } else { b << 32 | a } } else { self.r[k] } }
    pub fn float_result(&self, d: bool) -> u64 {
        let k = self.im.abi.fret;
        match self.im.e.arch {
            Arch::X86 if self.quick.2 => if d { self.x[0] as u64 } else { self.x[0] as u32 as u64 },
            Arch::X86 => { let v = self.t[crate::x86::ST as usize - 96]; if d { v } else { (f64::from_bits(v) as f32).to_bits() as u64 } }
            Arch::Arm if !self.im.e.hard_float() => self.result(d), Arch::Ppc | Arch::Ppc64 if !d => (f64::from_bits(self.x[k] as u64) as f32).to_bits() as u64, Arch::Mips if d => (self.x[k] as u32) as u64 | (self.x[k + 1] as u32 as u64) << 32,
            _ => if d { self.x[k] as u64 } else { self.x[k] as u32 as u64 },
        }
    }
    /// Ask a resolver which version of a function this (plain) machine should use.
    fn choose(&mut self, resolver: u64) -> X<u64> {
        if let Some(t) = self.chosen.get(&resolver) { return Ok(*t) }
        let mut m = Emu::new(self.im);
        m.reset(0);
        // Resolvers are told the processor's features: none.
        for k in self.im.abi.gp { m.r[*k] = 0 }
        m.enter(resolver)?;
        while !m.block()? {}
        let t = m.r[self.im.abi.ret];
        self.chosen.insert(resolver, t);
        Ok(t)
    }
    /// Call back into the program from a simulated library function.
    fn callback(&mut self, f: u64, args: &[u64]) -> X<u64> {
        let (ip, sp, lr) = (self.ip, self.r[self.im.abi.sp], if self.im.abi.lr == STACKED { 0 } else { self.rd(self.im.abi.lr as Reg) });
        self.r[self.im.abi.sp] = sp / 16 * 16 - 64;
        self.place_args(&args.iter().map(|a| Av::Int(*a)).collect::<Vec<_>>())?;
        self.enter(f)?;
        while !self.block()? {}
        self.ip = ip;
        self.r[self.im.abi.sp] = sp;
        if self.im.abi.lr != STACKED { self.wr(self.im.abi.lr as Reg, lr) }
        Ok(self.r[self.im.abi.ret])
    }
    /// The `k`th whole-number argument of the library function being entered.
    fn arg(&mut self, k: usize) -> X<u64> {
        let b = &self.im.abi;
        if k < b.gp.len() { return Ok(self.r[b.gp[k]]) }
        let n = self.ptr();
        let at = self.r[b.sp] + b.above + ((k - if self.im.win && self.im.e.arch == Arch::X64 { 4 } else { b.gp.len() }) * n) as u64;
        self.read(at, n)
    }
    /// A library function is done: go back to the caller.
    fn leave(&mut self) -> X<()> {
        if self.im.abi.lr == STACKED { let (sp, n) = (self.r[4], self.ptr()); self.ip = self.read(sp, n)?; self.r[4] += n as u64 } else { self.ip = self.rd(self.im.abi.lr as Reg) }
        Ok(())
    }
    fn block(&mut self) -> X<bool> {
        if self.ip == self.im.at.ret { return Ok(true) }
        if self.ip >= self.im.at.pick && self.ip < self.im.at.pick + self.im.picks.len() as u64 * 16 { self.ip = self.choose(self.im.picks[((self.ip - self.im.at.pick) / 16) as usize])?; return Ok(false) }
        if self.ip >= self.im.at.imports && self.ip < self.im.at.imports + self.im.names.len() as u64 * 16 {
            let n = &self.im.names[((self.ip - self.im.at.imports) / 16) as usize];
            if !self.calls.contains(n) { self.calls.insert(n.clone()); }
            self.steps += 20;
            self.library(n)?;
            self.leave()?;
            return Ok(false);
        }
        if self.im.e.arch != Arch::X64 || self.im.common { return self.common() }
        let at = self.ip;
        let b = match self.blocks.get(&at) {
            Some(b) => b.clone(),
            None => {
                let s = self.im.e.segs.iter().find(|s| s.exec && at >= s.va && at - s.va < s.len as u64).ok_or(Stop::Fault(at, at))?;
                let c = &self.im.e.data[s.off + (at - s.va) as usize..s.off + s.len];
                let mut v = vec![];
                for i in Decoder::with_ip(64, &c[..c.len().min(4096)], at, DecoderOptions::NONE) {
                    let end = i.flow_control() != FlowControl::Next;
                    v.push(i);
                    if end || v.len() >= 200 { break }
                }
                let b = Rc::new(v);
                self.blocks.insert(at, b.clone());
                b
            }
        };
        self.starts.insert(at);
        self.steps += b.len() as u64;
        if self.steps > self.limit { return Err(Stop::TooLong) }
        for i in b.iter() { self.ip = i.ip(); self.step(i)?; }
        if let Some(l) = b.last() && matches!(l.flow_control(), FlowControl::ConditionalBranch | FlowControl::IndirectBranch) { self.edges.insert((l.ip() << 32) ^ self.ip); }
        Ok(false)
    }

    // The common language ------------------------------------------------------------------------------
    fn common(&mut self) -> X<bool> {
        let at = self.ip;
        let b = match self.code.get(&at) { Some(b) => b.clone(), None => { let b = Rc::new(lift::block(self.im.e, at)); if b.is_empty() { return Err(Stop::Fault(at, at)) } self.code.insert(at, b.clone()); b } };
        self.starts.insert(at);
        self.steps += b.len() as u64;
        if self.steps > self.limit { return Err(Stop::TooLong) }
        for s in b.iter() {
            self.ip = s.ip;
            let to = self.run(&s.code)?;
            if s.end { self.ip = to.unwrap_or(s.next); if s.fork { self.edges.insert((s.ip << 32) ^ self.ip); } return Ok(false) }
            if let Some(t) = to { self.ip = t; return Ok(false) }
            self.ip = s.next;
        }
        Ok(false)
    }
    /// Run one instruction's statements; the address it goes to if it jumps.
    fn run(&mut self, code: &[S]) -> X<Option<u64>> {
        for s in code {
            match s {
                S::Set(r, e) => { let v = self.val(e)?; self.wr(*r, v) }
                S::St(a, v, n) => { let (a, v) = (self.val(a)?, self.val(v)?); self.write(a, *n as usize, v)? }
                S::Fl(k, f) => { let (a, b, c) = (self.val(&f.a)?, self.val(&f.b)?, self.val(&f.c)?); if matches!(f.op, ir::Fo::Sub) { self.note(a & ir::mask(f.w), b & ir::mask(f.w)) } self.fl[*k as usize] = ir::bits(f.op, f.w, a, b, c) }
                S::Br(c, t) => if self.val(c)? != 0 { return Ok(Some(*t)) },
                S::Call(To::At(t)) | S::Jmp(To::At(t)) => return Ok(Some(*t)),
                S::Call(To::Reg(e)) | S::Jmp(To::Reg(e)) => return Ok(Some(self.val(e)?)),
                S::Ret => return Ok(Some(self.rd(self.im.abi.lr as Reg))),
                S::If(c, v) => if self.val(c)? != 0 && let Some(t) = self.run(v)? { return Ok(Some(t)) },
                S::Vec(o) => self.lanes(o)?,
                S::No(t) => return Err(Stop::Unsupported(format!("instruction {t} at {:#x}", self.ip))),
            }
        }
        Ok(None)
    }
    fn rd(&self, r: Reg) -> u64 { let k = r as usize; match k { 0..32 => self.r[k], 32..64 => self.x[k - 32] as u64, 64..96 => (self.x[k - 64] >> 64) as u64, 128..160 => self.x[k - 96] as u64, 160..192 => (self.x[k - 128] >> 64) as u64, _ => self.t[k - 96] } }
    fn wr(&mut self, r: Reg, v: u64) { let k = r as usize; match k { 0..32 => self.r[k] = v, 32..64 => { let x = &mut self.x[k - 32]; *x = *x >> 64 << 64 | v as u128 } 64..96 | 160..192 => { let x = &mut self.x[if k < 96 { k - 64 } else { k - 128 }]; *x = *x & u64::MAX as u128 | (v as u128) << 64 } 128..160 => { let x = &mut self.x[k - 96]; *x = *x >> 64 << 64 | v as u128 } _ => self.t[k - 96] = v } }
    fn val(&mut self, e: &E) -> X<u64> {
        Ok(match e {
            E::K(v) => *v,
            E::R(r) => self.rd(*r),
            E::Ld(a, n) => { let a = self.val(a)?; self.read(a, *n as usize)? }
            E::Un(o, w, a) => { let v = self.val(a)?; ir::un_op(*o, *w, v) }
            E::Bi(o, w, a, b) => {
                let (x, y) = (self.val(a)?, self.val(b)?);
                if o.test() && !o.float() { self.note(x & ir::mask(*w), y & ir::mask(*w)) }
                match ir::bi_op(*o, *w, x, y) { Some(v) => v, None => match (self.im.e.arch, o) { (Arch::Riscv64 | Arch::Riscv32, B::DivS | B::DivU) => ir::mask(*w), (Arch::Riscv64 | Arch::Riscv32, _) => x & ir::mask(*w), (Arch::Arm64 | Arch::Arm, _) => 0, _ => return Err(Stop::Ended("division by zero".into())) } }
            }
            E::Sel(c, a, b) => if self.val(c)? != 0 { self.val(a)? } else { self.val(b)? },
            E::Cc(c, s) => self.fl[*s as usize].is(*c).ok_or_else(|| Stop::Unsupported("a condition left over from an earlier instruction".into()))? as u64,
            E::Of(c, f) => { let (a, b, k) = (self.val(&f.a)?, self.val(&f.b)?, self.val(&f.c)?); ir::bits(f.op, f.w, a, b, k).is(*c).ok_or_else(|| Stop::Unsupported("an unusual condition".into()))? as u64 }
            E::Fma(w, x) => { let (a, b, c) = (self.val(&x[0])?, self.val(&x[1])?, self.val(&x[2])?); ir::fma(*w, a, b, c) }
            E::Div2(sg, rem, w, x) => {
                let (h, l, d) = (self.val(&x[0])? & ir::mask(*w), self.val(&x[1])? & ir::mask(*w), self.val(&x[2])? & ir::mask(*w));
                let n = (h as u128) << (*w as u32 * 8) | l as u128;
                if d == 0 { return Err(Stop::Ended("division by zero".into())) }
                (if *sg { let s = 128 - *w as u32 * 16; let (n, d) = (((n << s) as i128) >> s, ir::sx(d, *w) as i128); (if *rem { n % d } else { n / d }) as u64 } else if *rem { (n % d as u128) as u64 } else { (n / d as u128) as u64 }) & ir::mask(*w)
            }
            E::Name(n, v) => {
                let v = v.iter().map(|e| self.val(e)).collect::<X<Vec<u64>>>()?;
                let by = |x: u64| x.to_le_bytes();
                match n.as_str() {
                    "movs8" | "movs16" | "movs32" | "movs64" | "stos8" | "stos16" | "stos32" | "stos64" => {
                        let w = n[4..].parse::<u64>().unwrap() / 8; let len = v[2].checked_mul(w).filter(|n| *n <= 1 << 24).ok_or(Stop::TooLong)?; self.steps += len / 8;
                        if n.starts_with('s') { let one = by(v[1]); let d: Vec<u8> = one[..w as usize].iter().copied().cycle().take(len as usize).collect(); self.write_n(v[0], &d)? }
                        else if v[0] > v[1] && v[0] < v[1] + len { for k in 0..v[2] { let x = self.read(v[1] + k * w, w as usize)?; self.write(v[0] + k * w, w as usize, x)? } } else { let d = self.bytes(v[1], len)?; self.write_n(v[0], &d)? }
                        return Ok(0);
                    }
                    "sin" | "cos" | "tan" | "log2" | "exp2" | "atan2" | "fmod" => { let f = |k: usize| f64::from_bits(v[k]); return Ok(match n.as_str() { "sin" => f(0).sin(), "cos" => f(0).cos(), "tan" => f(0).tan(), "log2" => f(0).log2(), "exp2" => f(0).exp2(), "atan2" => f(0).atan2(f(1)), _ => f(0) % f(1) }.to_bits()) }
                    "sign_bits" => return Ok((0..16).fold(0, |o, k| o | (v[k / 8] >> (k % 8 * 8 + 7) & 1) << k)),
                    "sum_abs_diff8" => return Ok(by(v[0]).iter().zip(by(v[1])).map(|(a, b)| a.abs_diff(b) as u64).sum()),
                    "pick8" => { let t = [by(v[0]), by(v[1])].concat(); return Ok(u64::from_le_bytes(by(v[2]).map(|i| if i & 0x80 != 0 { 0 } else { t[i as usize & 15] }))) }
                    "pack_su8" | "pack_ss8" | "pack_su16" | "pack_ss16" => { let w: u32 = if n.ends_with("16") { 16 } else { 8 }; let u = n.contains("su"); let (lo, hi) = if u { (0i64, (1 << w) - 1) } else { (-(1i64 << (w - 1)), (1i64 << (w - 1)) - 1) }; let per = 32 / w; return Ok((0..64 / w).fold(0, |o, j| { let x = ir::sx(v[(j / per) as usize] >> (j % per * w * 2), (w / 4) as u8).clamp(lo, hi) as u64 & ir::mask((w / 8) as u8); o | x << (j * w) })) }
                    _ => {}
                }
                match n.strip_prefix("crc32") {
                    Some(n) => { let (poly, n) = match n.strip_prefix('c') { Some(n) => (0x82f6_3b78u32, n), None => (0xedb8_8320, n) }; let k = match n { "b" => 1, "h" => 2, "w" => 4, _ => 8 }; let mut c = v[0] as u32; for b in &v[1].to_le_bytes()[..k] { c ^= *b as u32; for _ in 0..8 { c = c >> 1 ^ if c & 1 != 0 { poly } else { 0 } } } c as u64 }
                    None => return Err(Stop::Unsupported(format!("operation {n}"))),
                }
            }
        })
    }
    fn lanes(&mut self, o: &Vo) -> X<()> {
        let g = |m: &Self, r: Reg| match r { 200 => m.tv, Reg::MAX => 0, r => m.x[r as usize & 63] };
        let (a, b, c) = (g(self, o.a), g(self, o.b), g(self, o.d));
        let v = match o.op {
            ir::Vf::Tbl(n) | ir::Vf::Tbx(n) => { let t: Vec<u8> = (0..n as Reg).flat_map(|k| g(self, (o.a + k) & 31).to_le_bytes()).collect(); let (ix, old) = (b.to_le_bytes(), c.to_le_bytes()); let mut r = [0u8; 16]; for k in 0..o.n as usize { r[k] = t.get(ix[k] as usize).copied().unwrap_or(if matches!(o.op, ir::Vf::Tbx(_)) { old[k] } else { 0 }) } u128::from_le_bytes(r) }
            _ => ir::vec(o, a, b, c).ok_or_else(|| Stop::Unsupported(format!("vector operation {:?} at {:#x}", o.op, self.ip)))?,
        };
        if o.d == 200 { self.tv = v } else { self.x[o.d as usize & 63] = v }
        Ok(())
    }

    fn step(&mut self, i: &Instruction) -> X<()> {
        let next = i.next_ip();
        self.ip = next;
        let m = i.mnemonic();
        let n = if i.op_count() > 0 { self.size(i, 0) } else { 8 };
        if i.has_lock_prefix() || i.op_count() == 0 { /* single-threaded, so LOCK changes nothing */ }
        macro_rules! at { ($e:expr) => {{ let r = $e; if r.is_err() { self.ip = i.ip() } r }}; }
        match m {
            M::Nop | M::Endbr64 | M::Pause | M::Prefetcht0 | M::Prefetcht1 | M::Prefetcht2 | M::Prefetchnta | M::Prefetchw | M::Lfence | M::Mfence | M::Sfence | M::Emms | M::Vzeroupper => {}
            M::Mov if i.op1_kind() != OpKind::Register || !i.op1_register().is_segment_register() => { let v = at!(self.get(i, 1))?; at!(self.put_op(i, 0, v))? }
            M::Lea => { let a = self.ea(i); self.set(i.op0_register(), a) }
            M::Movzx => { let v = at!(self.get(i, 1))?; self.set(i.op0_register(), v) }
            M::Movsx | M::Movsxd => { let k = self.size(i, 1); let v = at!(self.get(i, 1))?; self.set(i.op0_register(), sx(v, k) as u64) }
            M::Push => { let v = at!(self.get(i, 0))?; self.r[4] -= 8; let a = self.r[4]; at!(self.write(a, 8, v))? }
            M::Pop => { let a = self.r[4]; let v = at!(self.read(a, 8))?; self.r[4] += 8; at!(self.put_op(i, 0, v))? }
            M::Leave => { let a = self.r[5]; let v = at!(self.read(a, 8))?; self.r[4] = a + 8; self.r[5] = v }
            M::Xchg => { let (a, b) = (at!(self.get(i, 0))?, at!(self.get(i, 1))?); at!(self.put_op(i, 0, b))?; self.put_op(i, 1, a)? }
            M::Xadd => { let (a, b) = (at!(self.get(i, 0))?, self.get(i, 1)?); let v = self.add(a, b, false, n); self.put_op(i, 1, a)?; at!(self.put_op(i, 0, v))? }
            M::Cmpxchg => { let d = at!(self.get(i, 0))?; let a = self.r[0] & mask(n); self.sub(a, d, false, n); if self.zf { let s = self.get(i, 1)?; at!(self.put_op(i, 0, s))? } else { let r = [R::AL, R::AX, R::EAX, R::RAX][n.trailing_zeros() as usize]; self.set(r, d) } }
            M::Bswap => { let v = self.get(i, 0)?; self.put_op(i, 0, if n == 8 { v.swap_bytes() } else { (v as u32).swap_bytes() as u64 })? }
            M::Movbe => { let v = at!(self.get(i, 1))?; at!(self.put_op(i, 0, v.swap_bytes() >> (64 - n * 8)))? }
            M::Cbw => self.set(R::AX, sx(self.r[0], 1) as u64),
            M::Cwde => self.set(R::EAX, sx(self.r[0], 2) as u64),
            M::Cdqe => self.r[0] = sx(self.r[0], 4) as u64,
            M::Cwd => self.set(R::DX, (sx(self.r[0], 2) >> 63) as u64),
            M::Cdq => self.set(R::EDX, (sx(self.r[0], 4) >> 63) as u64),
            M::Cqo => self.r[2] = (self.r[0] as i64 >> 63) as u64,
            M::Clc => self.cf = false, M::Stc => self.cf = true, M::Cmc => self.cf = !self.cf, M::Cld => self.df = false, M::Std => self.df = true,

            M::Add | M::Adc | M::Sub | M::Sbb | M::And | M::Or | M::Xor => {
                let (a, b) = (at!(self.get(i, 0))?, at!(self.get(i, 1))?);
                let c = self.cf;
                let v = match m { M::Add => self.add(a, b, false, n), M::Adc => self.add(a, b, c, n), M::Sub => { if n > 1 { self.note(a, b & mask(n)) } self.sub(a, b, false, n) } M::Sbb => self.sub(a, b, c, n), M::And => self.logic(a & b, n), M::Or => self.logic(a | b, n), _ => self.logic(a ^ b, n) };
                at!(self.put_op(i, 0, v))?
            }
            M::Cmp => { let (a, b) = (at!(self.get(i, 0))?, at!(self.get(i, 1))?); self.note(a, b & mask(n)); self.sub(a, b, false, n); }
            M::Test => { let (a, b) = (at!(self.get(i, 0))?, at!(self.get(i, 1))?); self.logic(a & b, n); }
            M::Inc | M::Dec => { let a = at!(self.get(i, 0))?; let c = self.cf; let v = if m == M::Inc { self.add(a, 1, false, n) } else { self.sub(a, 1, false, n) }; self.cf = c; at!(self.put_op(i, 0, v))? }
            M::Neg => { let a = at!(self.get(i, 0))?; let v = self.sub(0, a, false, n); at!(self.put_op(i, 0, v))? }
            M::Not => { let a = at!(self.get(i, 0))?; at!(self.put_op(i, 0, !a & mask(n)))? }
            M::Imul if i.op_count() > 1 => {
                let k = i.op_count();
                let (a, b) = if k == 2 { (self.get(i, 0)?, at!(self.get(i, 1))?) } else { (at!(self.get(i, 1))?, i.immediate(2)) };
                let w = sx(a, n) as i128 * sx(b, n) as i128;
                let v = w as u64 & mask(n);
                self.cf = sx(v, n) as i128 != w;
                self.of = self.cf;
                self.set(i.op0_register(), v)
            }
            M::Mul | M::Imul => {
                let b = at!(self.get(i, 0))?;
                let a = self.r[0] & mask(n);
                let w = if m == M::Mul { a as u128 * b as u128 } else { (sx(a, n) as i128 * sx(b, n) as i128) as u128 };
                let (lo, hi) = (w as u64 & mask(n), (w >> (n * 8)) as u64 & mask(n));
                match n { 1 => self.set(R::AX, w as u64), 2 => { self.set(R::AX, lo); self.set(R::DX, hi) } 4 => { self.set(R::EAX, lo); self.set(R::EDX, hi) } _ => { self.r[0] = lo; self.r[2] = hi } }
                self.cf = if m == M::Mul { hi != 0 } else { sx(lo, n) as i128 != w as i128 };
                self.of = self.cf
            }
            M::Div | M::Idiv => {
                let b = at!(self.get(i, 0))?;
                let trap = || Stop::Ended("a divide error (division by zero or overflow)".into());
                if b == 0 { return Err(trap()) }
                let a = if n == 1 { (self.r[0] & 0xffff) as u128 } else { ((self.r[2] & mask(n)) as u128) << (n * 8) | (self.r[0] & mask(n)) as u128 };
                let (q, r) = if m == M::Div {
                    let (q, r) = (a / b as u128, a % b as u128);
                    if q > mask(n) as u128 { return Err(trap()) }
                    (q as u64, r as u64)
                } else {
                    let s = 128 - n * 16;
                    let a = if s == 0 { a as i128 } else { ((a << s) as i128) >> s };
                    let b = sx(b, n) as i128;
                    let (q, r) = (a.wrapping_div(b), a.wrapping_rem(b));
                    if sx(q as u64, n) as i128 != q { return Err(trap()) }
                    (q as u64, r as u64)
                };
                match n { 1 => self.set(R::AX, q & 0xff | (r & 0xff) << 8), 2 => { self.set(R::AX, q); self.set(R::DX, r) } 4 => { self.set(R::EAX, q); self.set(R::EDX, r) } _ => { self.r[0] = q; self.r[2] = r } }
            }
            M::Shl | M::Sal | M::Shr | M::Sar | M::Rol | M::Ror | M::Rcl | M::Rcr => {
                let a = at!(self.get(i, 0))?;
                let c = (self.get(i, 1)? & if n == 8 { 63 } else { 31 }) as u32;
                let b = n as u32 * 8;
                if c != 0 {
                    let v = match m {
                        M::Shl | M::Sal => { let w = (a as u128) << c; self.cf = w >> b & 1 != 0; let v = w as u64 & mask(n); self.szp(v, n); self.of = top(v, n) != self.cf; v }
                        M::Shr => { self.cf = c <= b && a >> (c - 1) & 1 != 0; let v = if c >= 64 { 0 } else { a >> c }; self.szp(v, n); self.of = top(a, n); v }
                        M::Sar => { let s = sx(a, n); self.cf = s >> (c - 1).min(63) & 1 != 0; let v = (s >> c.min(63)) as u64 & mask(n); self.szp(v, n); self.of = false; v }
                        M::Rol => { let c = c % b; let v = if c == 0 { a } else { (a << c | a >> (b - c)) & mask(n) }; self.cf = v & 1 != 0; self.of = top(v, n) != self.cf; v }
                        M::Ror => { let c = c % b; let v = if c == 0 { a } else { (a >> c | a << (b - c)) & mask(n) }; self.cf = top(v, n); self.of = top(v, n) != (v >> (b - 2) & 1 != 0); v }
                        _ => {
                            let mut v = a;
                            for _ in 0..c % (b + 1) { if m == M::Rcl { let t = top(v, n); v = (v << 1 | self.cf as u64) & mask(n); self.cf = t } else { let t = v & 1 != 0; v = v >> 1 | (self.cf as u64) << (b - 1); self.cf = t } }
                            self.of = if m == M::Rcl { top(v, n) != self.cf } else { top(v, n) != (v >> (b - 2) & 1 != 0) };
                            v
                        }
                    };
                    at!(self.put_op(i, 0, v))?
                } else if n == 4 { at!(self.put_op(i, 0, a))? }
            }
            M::Shld | M::Shrd => {
                let (a, s) = (at!(self.get(i, 0))?, self.get(i, 1)?);
                let c = (self.get(i, 2)? & if n == 8 { 63 } else { 31 }) as u32;
                let b = n as u32 * 8;
                if c > b { return Err(self.no(i)) }
                if c != 0 {
                    let v = if m == M::Shld { self.cf = a >> (b - c) & 1 != 0; ((a as u128) << c | (s as u128) >> (b - c)) as u64 } else { self.cf = a >> (c - 1) & 1 != 0; ((a as u128) >> c | (s as u128) << (b - c)) as u64 } & mask(n);
                    self.szp(v, n);
                    self.of = top(v ^ a, n);
                    at!(self.put_op(i, 0, v))?
                }
            }
            M::Bt | M::Bts | M::Btr | M::Btc => {
                let c = self.get(i, 1)?;
                let bit;
                if i.op0_kind() == OpKind::Memory && i.op1_kind() == OpKind::Register {
                    let a = self.ea(i).wrapping_add((sx(c, n) >> 3) as u64);
                    let v = at!(self.read(a, 1))?;
                    bit = c & 7;
                    self.cf = v >> bit & 1 != 0;
                    let w = match m { M::Bts => v | 1 << bit, M::Btr => v & !(1 << bit), M::Btc => v ^ 1 << bit, _ => v };
                    if m != M::Bt { at!(self.write(a, 1, w))? }
                } else {
                    let v = at!(self.get(i, 0))?;
                    bit = c & (n as u64 * 8 - 1);
                    self.cf = v >> bit & 1 != 0;
                    let w = match m { M::Bts => v | 1 << bit, M::Btr => v & !(1 << bit), M::Btc => v ^ 1 << bit, _ => v };
                    if m != M::Bt { at!(self.put_op(i, 0, w))? }
                }
            }
            M::Bsf | M::Bsr => { let v = at!(self.get(i, 1))?; self.zf = v == 0; if v != 0 { self.set(i.op0_register(), if m == M::Bsf { v.trailing_zeros() } else { 63 - v.leading_zeros() } as u64) } }
            M::Tzcnt | M::Lzcnt => { let v = at!(self.get(i, 1))?; let b = n as u32 * 8; let c = if v == 0 { b } else if m == M::Tzcnt { v.trailing_zeros() } else { v.leading_zeros() - (64 - b) }; self.cf = v == 0; self.zf = c == 0; self.set(i.op0_register(), c as u64) }
            M::Popcnt => { let v = at!(self.get(i, 1))?; self.logic(v, n); self.set(i.op0_register(), v.count_ones() as u64) }
            M::Shlx | M::Shrx | M::Sarx => { let a = at!(self.get(i, 1))?; let c = self.get(i, 2)? & if n == 8 { 63 } else { 31 }; self.set(i.op0_register(), match m { M::Shlx => a << c, M::Shrx => a >> c, _ => (sx(a, n) >> c) as u64 }) }
            M::Rorx => { let a = at!(self.get(i, 1))?; let c = i.immediate(2) as u32 & (n as u32 * 8 - 1); self.set(i.op0_register(), if n == 8 { a.rotate_right(c) } else { (a as u32).rotate_right(c) as u64 }) }
            M::Andn => { let v = !self.get(i, 1)? & at!(self.get(i, 2))?; let v = self.logic(v, n); self.set(i.op0_register(), v) }
            M::Bzhi => { let a = at!(self.get(i, 1))?; let c = self.get(i, 2)? & 0xff; let v = if c < n as u64 * 8 { a & ((1 << c) - 1) } else { a }; self.logic(v, n); self.cf = c >= n as u64 * 8; self.set(i.op0_register(), v) }
            M::Blsr | M::Blsi | M::Blsmsk => { let a = at!(self.get(i, 1))?; let v = match m { M::Blsr => a & a.wrapping_sub(1), M::Blsi => a & a.wrapping_neg(), _ => a ^ a.wrapping_sub(1) } & mask(n); self.szp(v, n); self.of = false; self.cf = if m == M::Blsi { a != 0 } else { a == 0 }; self.set(i.op0_register(), v) }
            M::Mulx => { let w = (self.r[2] & mask(n)) as u128 * at!(self.get(i, 2))? as u128; self.set(i.op1_register(), w as u64); self.set(i.op0_register(), (w >> (n * 8)) as u64) }

            M::Jmp => { let t = if matches!(i.op0_kind(), OpKind::NearBranch64) { i.near_branch64() } else { at!(self.get(i, 0))? }; self.ip = t }
            M::Call => { let t = if i.op0_kind() == OpKind::NearBranch64 { i.near_branch64() } else { at!(self.get(i, 0))? }; self.r[4] -= 8; let a = self.r[4]; at!(self.write(a, 8, next))?; self.ip = t }
            M::Ret => { let a = self.r[4]; let t = at!(self.read(a, 8))?; self.r[4] += 8 + if i.op_count() > 0 { i.immediate(0) } else { 0 }; self.ip = t }
            M::Ud2 | M::Hlt | M::Int3 => return Err(Stop::Ended("a trap instruction".into())),
            _ if i.is_jcc_short_or_near() => if self.cond(i.condition_code()) { self.ip = i.near_branch64() },
            _ if i.condition_code() != CC::None && i.op_count() == 1 => { let v = self.cond(i.condition_code()) as u64; at!(self.put_op(i, 0, v))? }
            _ if i.condition_code() != CC::None && i.op_count() == 2 => { let v = at!(self.get(i, 1))?; let v = if self.cond(i.condition_code()) { v } else { self.get(i, 0)? }; self.set(i.op0_register(), v) }

            M::Movsb | M::Movsw | M::Movsd | M::Movsq | M::Stosb | M::Stosw | M::Stosd | M::Stosq | M::Lodsb | M::Lodsd | M::Lodsq | M::Scasb | M::Cmpsb if i.is_string_instruction() => at!(self.string(i))?,
            M::Cpuid => { let leaf = self.r[0] as u32; self.r[0] = if leaf == 0 { 1 } else { 0 }; self.r[3] = 0; self.r[1] = 0; self.r[2] = if leaf == 1 { 0x0700_0000 } else { 0 } } // plain SSE2 machine
            _ => { let r = self.vector(i); if r.is_err() { self.ip = i.ip() } r? }
        }
        Ok(())
    }
    fn note(&mut self, a: u64, b: u64) { if a != b && self.seen.len() < 4096 { self.seen.push((a, b)) } }

    fn string(&mut self, i: &Instruction) -> X<()> {
        let (kind, n) = match i.mnemonic() { M::Movsb => (0, 1), M::Movsw => (0, 2), M::Movsd => (0, 4), M::Movsq => (0, 8), M::Stosb => (1, 1), M::Stosw => (1, 2), M::Stosd => (1, 4), M::Stosq => (1, 8), M::Lodsb => (2, 1), M::Lodsd => (2, 4), M::Lodsq => (2, 8), M::Scasb => (3, 1), _ => (4, 1) };
        let rep = i.has_rep_prefix() || i.has_repne_prefix();
        let d = if self.df { (n as u64).wrapping_neg() } else { n as u64 };
        loop {
            if rep { if self.r[1] == 0 { return Ok(()) } self.r[1] -= 1; self.steps += 1; if self.steps > self.limit { return Err(Stop::TooLong) } }
            let (s, t) = (self.r[6], self.r[7]);
            match kind {
                0 => { let v = self.read(s, n)?; self.write(t, n, v)?; self.r[6] = s.wrapping_add(d); self.r[7] = t.wrapping_add(d) }
                1 => { let v = self.r[0]; self.write(t, n, v)?; self.r[7] = t.wrapping_add(d) }
                2 => { let v = self.read(s, n)?; self.set([R::AL, R::AX, R::EAX, R::RAX][n.trailing_zeros() as usize], v); self.r[6] = s.wrapping_add(d) }
                3 => { let v = self.read(t, 1)?; let a = self.r[0]; self.sub(a, v, false, 1); self.r[7] = t.wrapping_add(d) }
                _ => { let (a, b) = (self.read(s, 1)?, self.read(t, 1)?); self.sub(a, b, false, 1); self.r[6] = s.wrapping_add(d); self.r[7] = t.wrapping_add(d) }
            }
            if !rep || (kind >= 3 && self.zf == i.has_repne_prefix()) { return Ok(()) }
        }
    }

    fn vector(&mut self, i: &Instruction) -> X<()> {
        let m = i.mnemonic();
        if i.op_count() == 0 || (0..i.op_count()).any(|k| i.op_kind(k) == OpKind::Register && { let r = i.op_register(k); !r.is_gpr() && !r.is_xmm() }) { return Err(self.no(i)) }
        // The three-operand AVX forms are different instructions; none are modelled.
        if format!("{m:?}").starts_with('V') { return Err(self.no(i)) }
        let store = i.op0_kind() == OpKind::Memory;
        let d = i.op0_register();
        let dx = d.is_xmm();
        let dn = if dx { d.number() } else { 0 };
        let a = if dx { self.x[dn] } else { 0 };
        const LO: u128 = u64::MAX as u128;
        let (f, g) = (|v: u128| f32::from_bits(v as u32), |v: u128| f64::from_bits(v as u64));
        let lo4 = |a: u128, v: f32| a & !0xffff_ffff | v.to_bits() as u128;
        let lo8 = |a: u128, v: f64| a & !LO | v.to_bits() as u128;
        // Moves first: they are the ones that can store.
        match m {
            M::Movaps | M::Movups | M::Movdqa | M::Movdqu | M::Movapd | M::Movupd | M::Lddqu | M::Movntdq | M::Movntps => {
                let v = self.getx(i, 1)?;
                if (store || i.op1_kind() == OpKind::Memory) && matches!(m, M::Movaps | M::Movdqa | M::Movapd) && self.ea(i) % 16 != 0 { return Err(Stop::Ended("a misaligned vector access".into())) }
                if store { let p = self.ea(i); return self.write_n(p, &v.to_le_bytes()) }
                self.x[dn] = v;
                return Ok(());
            }
            M::Movd | M::Movq => { let v = self.getx(i, 1)?; let n = if m == M::Movd { 4 } else { 8 }; let v = v & mask(n) as u128; if dx { self.x[dn] = v; return Ok(()) } return self.put_op(i, 0, v as u64) }
            M::Movss | M::Movsd => {
                let n = if m == M::Movss { 4 } else { 8 };
                let k = mask(n) as u128;
                let v = self.getx(i, 1)? & k;
                if store { let p = self.ea(i); return self.write(p, n, v as u64) }
                self.x[dn] = if i.op1_kind() == OpKind::Memory { v } else { a & !k | v };
                return Ok(());
            }
            M::Movhps | M::Movhpd | M::Movlps | M::Movlpd => {
                let hi = matches!(m, M::Movhps | M::Movhpd);
                if store { let v = self.getx(i, 1)?; let p = self.ea(i); return self.write(p, 8, (if hi { v >> 64 } else { v }) as u64) }
                let v = self.getx(i, 1)? & LO;
                self.x[dn] = if hi { a & LO | v << 64 } else { a & !LO | v };
                return Ok(());
            }
            M::Pextrb | M::Pextrw | M::Pextrd | M::Pextrq => { let v = self.getx(i, 1)?; let n = match m { M::Pextrb => 1, M::Pextrw => 2, M::Pextrd => 4, _ => 8 }; let k = i.immediate(2) as usize & (16 / n - 1); return self.put_op(i, 0, (v >> (k * n * 8)) as u64 & mask(n)) }
            M::Stmxcsr => return self.put_op(i, 0, 0x1f80),
            M::Ldmxcsr => return if self.get(i, 0)? & 0xffc0 == 0x1f80 { Ok(()) } else { Err(self.no(i)) },
            _ => {}
        }
        if store { return Err(self.no(i)) }
        let b = self.getx(i, 1)?;
        let imm = if i.op_count() == 3 { i.immediate(2) as u32 } else { 0 };
        let shift = |v: u128, n: usize, left: bool, arith: bool| -> u128 {
            // A count given as a register is the full low 64 bits.
            let c = (b as u64).min(255) as u32;
            let bits = n as u32 * 8;
            let k = |x: u64| if arith { (sx(x, n) >> c.min(bits - 1)) as u64 } else if c >= bits { 0 } else if left { x << c } else { x >> c };
            match n { 2 => map::<2>(v, 0, |x, _| k(x)), 4 => map::<4>(v, 0, |x, _| k(x)), _ => map::<8>(v, 0, |x, _| k(x)) }
        };
        let unpack = |n: usize, high: bool| -> u128 { let (x, y) = if high { (a >> 64, b >> 64) } else { (a, b) }; let k = mask(n) as u128; (0..8 / n).fold(0, |o, j| o | ((x >> (j * n * 8) & k) | (y >> (j * n * 8) & k) << (n * 8)) << (j * n * 16)) };
        let pack = |n: usize, lo: i64, hi: i64| -> u128 { let c = 8 / n; (0..c * 2).fold(0, |o, j| { let s = if j < c { a } else { b }; let v = sx((s >> (j % c * n * 16)) as u64 & mask(n * 2), n * 2); o | ((sat(v, lo, hi) & mask(n)) as u128) << (j * n * 8) }) };
        let widen = |from: usize, to: usize, signed: bool| -> u128 { (0..16 / to).fold(0, |o, j| { let v = (b >> (j * from * 8)) as u64 & mask(from); o | ((if signed { sx(v, from) as u64 } else { v } & mask(to)) as u128) << (j * to * 8) }) };
        let min = |x: f64, y: f64| if x < y { x } else { y };
        let max = |x: f64, y: f64| if x > y { x } else { y };
        let fmin = |x: f32, y: f32| if x < y { x } else { y };
        let fmax = |x: f32, y: f32| if x > y { x } else { y };
        let test = |k: u32, x: f64, y: f64| -> bool { let u = x.is_nan() || y.is_nan(); let r = match k & 3 { 0 => x == y, 1 => x < y, 2 => x <= y, _ => u }; if k & 4 != 0 { !r } else { r } };
        let toint = |v: f64, n: usize, near: bool| -> u64 { let v = if near { v.round_ties_even() } else { v.trunc() }; if n == 8 { if v >= -9223372036854775808.0 && v < 9223372036854775808.0 { v as i64 as u64 } else { 1 << 63 } } else if (-2147483648.0..2147483648.0).contains(&v) { v as i32 as u32 as u64 } else { 1 << 31 } };
        let round = |v: f64| -> f64 { match imm & 3 { 0 => v.round_ties_even(), 1 => v.floor(), 2 => v.ceil(), _ => v.trunc() } };
        let sn = self.size(i, 1);
        let gn = d.size();
        self.x_or_gpr(i, match m {
            M::Pxor | M::Xorps | M::Xorpd => a ^ b, M::Por | M::Orps | M::Orpd => a | b, M::Pand | M::Andps | M::Andpd => a & b, M::Pandn | M::Andnps | M::Andnpd => !a & b,
            M::Paddb => map::<1>(a, b, |x, y| x + y), M::Paddw => map::<2>(a, b, |x, y| x + y), M::Paddd => map::<4>(a, b, |x, y| x + y), M::Paddq => map::<8>(a, b, u64::wrapping_add),
            M::Psubb => map::<1>(a, b, u64::wrapping_sub), M::Psubw => map::<2>(a, b, u64::wrapping_sub), M::Psubd => map::<4>(a, b, u64::wrapping_sub), M::Psubq => map::<8>(a, b, u64::wrapping_sub),
            M::Paddusb => map::<1>(a, b, |x, y| (x + y).min(255)), M::Paddusw => map::<2>(a, b, |x, y| (x + y).min(65535)), M::Psubusb | M::Psubusw => if m == M::Psubusb { map::<1>(a, b, u64::saturating_sub) } else { map::<2>(a, b, u64::saturating_sub) },
            M::Paddsb => map::<1>(a, b, |x, y| sat(sx(x, 1) + sx(y, 1), -128, 127)), M::Paddsw => map::<2>(a, b, |x, y| sat(sx(x, 2) + sx(y, 2), -32768, 32767)),
            M::Psubsb => map::<1>(a, b, |x, y| sat(sx(x, 1) - sx(y, 1), -128, 127)), M::Psubsw => map::<2>(a, b, |x, y| sat(sx(x, 2) - sx(y, 2), -32768, 32767)),
            M::Pmullw => map::<2>(a, b, |x, y| x * y), M::Pmulhuw => map::<2>(a, b, |x, y| x * y >> 16), M::Pmulhw => map::<2>(a, b, |x, y| (sx(x, 2) * sx(y, 2) >> 16) as u64), M::Pmulld => map::<4>(a, b, u64::wrapping_mul), M::Pmuludq => map::<8>(a, b, |x, y| (x & 0xffff_ffff) * (y & 0xffff_ffff)), M::Pmuldq => map::<8>(a, b, |x, y| (sx(x, 4) * sx(y, 4)) as u64),
            M::Pmaddwd => map::<4>(a, b, |x, y| (sx(x, 2) * sx(y, 2) + sx(x >> 16, 2) * sx(y >> 16, 2)) as u64), M::Pmaddubsw => map::<2>(a, b, |x, y| sat((x & 255) as i64 * sx(y, 1) + (x >> 8) as i64 * sx(y >> 8, 1), -32768, 32767)),
            M::Pcmpeqb => map::<1>(a, b, |x, y| if x == y { !0 } else { 0 }), M::Pcmpeqw => map::<2>(a, b, |x, y| if x == y { !0 } else { 0 }), M::Pcmpeqd => map::<4>(a, b, |x, y| if x == y { !0 } else { 0 }), M::Pcmpeqq => map::<8>(a, b, |x, y| if x == y { !0 } else { 0 }),
            M::Pcmpgtb => map::<1>(a, b, |x, y| if sx(x, 1) > sx(y, 1) { !0 } else { 0 }), M::Pcmpgtw => map::<2>(a, b, |x, y| if sx(x, 2) > sx(y, 2) { !0 } else { 0 }), M::Pcmpgtd => map::<4>(a, b, |x, y| if sx(x, 4) > sx(y, 4) { !0 } else { 0 }), M::Pcmpgtq => map::<8>(a, b, |x, y| if x as i64 > y as i64 { !0 } else { 0 }),
            M::Pmaxub => map::<1>(a, b, u64::max), M::Pminub => map::<1>(a, b, u64::min), M::Pmaxuw => map::<2>(a, b, u64::max), M::Pminuw => map::<2>(a, b, u64::min), M::Pmaxud => map::<4>(a, b, u64::max), M::Pminud => map::<4>(a, b, u64::min),
            M::Pmaxsw => map::<2>(a, b, |x, y| sx(x, 2).max(sx(y, 2)) as u64), M::Pminsw => map::<2>(a, b, |x, y| sx(x, 2).min(sx(y, 2)) as u64), M::Pmaxsd => map::<4>(a, b, |x, y| sx(x, 4).max(sx(y, 4)) as u64), M::Pminsd => map::<4>(a, b, |x, y| sx(x, 4).min(sx(y, 4)) as u64), M::Pmaxsb => map::<1>(a, b, |x, y| sx(x, 1).max(sx(y, 1)) as u64), M::Pminsb => map::<1>(a, b, |x, y| sx(x, 1).min(sx(y, 1)) as u64),
            M::Pavgb => map::<1>(a, b, |x, y| (x + y + 1) >> 1), M::Pavgw => map::<2>(a, b, |x, y| (x + y + 1) >> 1),
            M::Pabsb => map::<1>(b, 0, |x, _| sx(x, 1).unsigned_abs()), M::Pabsw => map::<2>(b, 0, |x, _| sx(x, 2).unsigned_abs()), M::Pabsd => map::<4>(b, 0, |x, _| sx(x, 4).unsigned_abs()),
            M::Psadbw => { let (x, y) = (l8(a), l8(b)); let s = |r: std::ops::Range<usize>| r.map(|k| x[k].abs_diff(y[k]) as u128).sum::<u128>(); s(0..8) | s(8..16) << 64 }
            M::Psllw => shift(a, 2, true, false), M::Pslld => shift(a, 4, true, false), M::Psllq => shift(a, 8, true, false), M::Psrlw => shift(a, 2, false, false), M::Psrld => shift(a, 4, false, false), M::Psrlq => shift(a, 8, false, false), M::Psraw => shift(a, 2, false, true), M::Psrad => shift(a, 4, false, true),
            M::Pslldq => { let c = b as u32 & 255; if c > 15 { 0 } else { a << (c * 8) } } M::Psrldq => { let c = b as u32 & 255; if c > 15 { 0 } else { a >> (c * 8) } }
            M::Punpcklbw => unpack(1, false), M::Punpcklwd => unpack(2, false), M::Punpckldq | M::Unpcklps => unpack(4, false), M::Punpcklqdq | M::Unpcklpd | M::Movlhps => a & LO | b << 64,
            M::Punpckhbw => unpack(1, true), M::Punpckhwd => unpack(2, true), M::Punpckhdq | M::Unpckhps => unpack(4, true), M::Punpckhqdq | M::Unpckhpd => a >> 64 | b >> 64 << 64, M::Movhlps => a & !LO | b >> 64,
            M::Pshufd => (0..4).fold(0, |o, k| o | (b >> ((imm >> (k * 2) & 3) * 32) & 0xffff_ffff) << (k * 32)),
            M::Pshuflw => (0..4).fold(b & !LO, |o, k| o | (b >> ((imm >> (k * 2) & 3) * 16) & 0xffff) << (k * 16)),
            M::Pshufhw => (0..4).fold(b & LO, |o, k| o | (b >> (64 + (imm >> (k * 2) & 3) * 16) & 0xffff) << (64 + k * 16)),
            M::Shufps => (0..4).fold(0, |o, k| o | (if k < 2 { a } else { b } >> ((imm >> (k * 2) & 3) * 32) & 0xffff_ffff) << (k * 32)),
            M::Shufpd => (a >> ((imm & 1) * 64) & LO) | (b >> ((imm >> 1 & 1) * 64) & LO) << 64,
            M::Pshufb => { let (x, y) = (l8(a), l8(b)); f8(std::array::from_fn(|k| if y[k] & 0x80 != 0 { 0 } else { x[(y[k] & 15) as usize] })) }
            M::Palignr => { let c = imm.min(32) as usize; let mut t = [0u8; 48]; t[..16].copy_from_slice(&l8(b)); t[16..32].copy_from_slice(&l8(a)); f8(t[c..c + 16].try_into().unwrap()) }
            M::Packuswb => pack(1, 0, 255), M::Packsswb => pack(1, -128, 127), M::Packssdw => pack(2, -32768, 32767), M::Packusdw => pack(2, 0, 65535),
            M::Pmovzxbw => widen(1, 2, false), M::Pmovzxbd => widen(1, 4, false), M::Pmovzxbq => widen(1, 8, false), M::Pmovzxwd => widen(2, 4, false), M::Pmovzxwq => widen(2, 8, false), M::Pmovzxdq => widen(4, 8, false),
            M::Pmovsxbw => widen(1, 2, true), M::Pmovsxbd => widen(1, 4, true), M::Pmovsxbq => widen(1, 8, true), M::Pmovsxwd => widen(2, 4, true), M::Pmovsxwq => widen(2, 8, true), M::Pmovsxdq => widen(4, 8, true),
            M::Pinsrb | M::Pinsrw | M::Pinsrd | M::Pinsrq => { let n = match m { M::Pinsrb => 1, M::Pinsrw => 2, M::Pinsrd => 4, _ => 8 }; let s = (imm as usize & (16 / n - 1)) * n * 8; let k = mask(n) as u128; a & !(k << s) | (b & k) << s }
            M::Pmovmskb => l8(b).iter().enumerate().fold(0, |o, (k, x)| o | ((x >> 7) as u128) << k),
            M::Movmskps => (0..4).fold(0, |o, k| o | (b >> (k * 32 + 31) & 1) << k), M::Movmskpd => (b >> 63 & 1) | (b >> 127) << 1,
            M::Ptest => { self.zf = a & b == 0; self.cf = !a & b == 0; self.sf = false; self.of = false; self.pf = false; return Ok(()) }
            M::Pclmulqdq => { let (x, y) = ((a >> ((imm & 1) * 64)) as u64, (b >> ((imm >> 4 & 1) * 64)) as u64); (0..64).fold(0u128, |o, k| if y >> k & 1 != 0 { o ^ (x as u128) << k } else { o }) }
            M::Movddup => b & LO | b << 64,

            M::Addsd => lo8(a, g(a) + g(b)), M::Subsd => lo8(a, g(a) - g(b)), M::Mulsd => lo8(a, g(a) * g(b)), M::Divsd => lo8(a, g(a) / g(b)), M::Minsd => lo8(a, min(g(a), g(b))), M::Maxsd => lo8(a, max(g(a), g(b))), M::Sqrtsd => lo8(a, g(b).sqrt()),
            M::Addss => lo4(a, f(a) + f(b)), M::Subss => lo4(a, f(a) - f(b)), M::Mulss => lo4(a, f(a) * f(b)), M::Divss => lo4(a, f(a) / f(b)), M::Minss => lo4(a, fmin(f(a), f(b))), M::Maxss => lo4(a, fmax(f(a), f(b))), M::Sqrtss => lo4(a, f(b).sqrt()),
            M::Addpd => mapd(a, b, |x, y| x + y), M::Subpd => mapd(a, b, |x, y| x - y), M::Mulpd => mapd(a, b, |x, y| x * y), M::Divpd => mapd(a, b, |x, y| x / y), M::Minpd => mapd(a, b, min), M::Maxpd => mapd(a, b, max), M::Sqrtpd => mapd(b, 0, |x, _| x.sqrt()),
            M::Addps => mapf(a, b, |x, y| x + y), M::Subps => mapf(a, b, |x, y| x - y), M::Mulps => mapf(a, b, |x, y| x * y), M::Divps => mapf(a, b, |x, y| x / y), M::Minps => mapf(a, b, fmin), M::Maxps => mapf(a, b, fmax), M::Sqrtps => mapf(b, 0, |x, _| x.sqrt()),
            M::Comisd | M::Ucomisd => { self.fcmp(g(a), g(b)); return Ok(()) } M::Comiss | M::Ucomiss => { self.fcmp(f(a) as f64, f(b) as f64); return Ok(()) }
            M::Cmpsd => a & !LO | if test(imm, g(a), g(b)) { LO } else { 0 },
            M::Cmpss => a & !0xffff_ffff | if test(imm, f(a) as f64, f(b) as f64) { 0xffff_ffff } else { 0 },
            M::Cmppd => map::<8>(a, b, |x, y| if test(imm, f64::from_bits(x), f64::from_bits(y)) { !0 } else { 0 }), M::Cmpps => map::<4>(a, b, |x, y| if test(imm, f32::from_bits(x as u32) as f64, f32::from_bits(y as u32) as f64) { !0 } else { 0 }),
            M::Cvtsi2sd => lo8(a, sx(b as u64, sn) as f64), M::Cvtsi2ss => lo4(a, sx(b as u64, sn) as f32),
            M::Cvttsd2si => toint(g(b), gn, false) as u128, M::Cvtsd2si => toint(g(b), gn, true) as u128, M::Cvttss2si => toint(f(b) as f64, gn, false) as u128, M::Cvtss2si => toint(f(b) as f64, gn, true) as u128,
            M::Cvtss2sd => lo8(a, f(b) as f64), M::Cvtsd2ss => lo4(a, g(b) as f32),
            M::Cvtdq2pd => (sx(b as u64, 4) as f64).to_bits() as u128 | ((sx((b >> 32) as u64, 4) as f64).to_bits() as u128) << 64, M::Cvtdq2ps => map::<4>(b, 0, |x, _| (sx(x, 4) as f32).to_bits() as u64),
            M::Cvtps2pd => (f(b) as f64).to_bits() as u128 | ((f(b >> 32) as f64).to_bits() as u128) << 64, M::Cvtpd2ps => (g(b) as f32).to_bits() as u128 | ((g(b >> 64) as f32).to_bits() as u128) << 32,
            M::Cvttps2dq => map::<4>(b, 0, |x, _| toint(f32::from_bits(x as u32) as f64, 4, false)), M::Cvtps2dq => map::<4>(b, 0, |x, _| toint(f32::from_bits(x as u32) as f64, 4, true)), M::Cvttpd2dq => toint(g(b), 4, false) as u128 | (toint(g(b >> 64), 4, false) as u128) << 32,
            M::Roundsd => lo8(a, round(g(b))), M::Roundss => lo4(a, round(f(b) as f64) as f32),
            _ => return Err(self.no(i)),
        });
        Ok(())
    }
    fn x_or_gpr(&mut self, i: &Instruction, v: u128) { let d = i.op0_register(); if d.is_xmm() { self.x[d.number()] = v } else { self.set(d, v as u64) } }

    // Library functions ---------------------------------------------------------------------------
    fn library(&mut self, name: &str) -> X<()> {
        let mut g = [0; 4];
        // Reading arguments that were never passed is harmless.
        for (k, v) in g.iter_mut().enumerate() { *v = self.arg(k).unwrap_or(0) }
        let [a, b, c, d] = g;
        // Fortified variants take the destination size as an extra argument; overflowing it aborts.
        let mut n = name;
        if let Some(k) = name.strip_prefix("__").and_then(|n| n.strip_suffix("_chk")).filter(|k| !k.ends_with("printf")) {
            let (need, room) = match k {
                "memcpy" | "memmove" | "memset" | "strncpy" | "stpncpy" => (c, d),
                "strcpy" | "stpcpy" => (self.cstr(b)?.len() as u64 + 1, c),
                "strcat" => (self.cstr(a)?.len() as u64 + self.cstr(b)?.len() as u64 + 1, c),
                _ => return Err(Stop::Unsupported(format!("library function {name}"))),
            };
            if need > room { return Err(Stop::Ended("__chk_fail (buffer overflow detected)".into())) }
            n = k;
        }
        if let Some(k) = n.strip_suffix("64") { n = k }
        let lower = |x: u8| x.to_ascii_lowercase();
        let order = |x: &[u8], y: &[u8]| -> u64 { let k = x.iter().zip(y).position(|(p, q)| p != q); (match k { Some(k) => x[k] as i32 - y[k] as i32, None => x.get(y.len()).map_or(0, |v| *v as i32) - y.get(x.len()).map_or(0, |v| *v as i32) }) as u32 as u64 };
        let r = match n {
            "strlen" => self.cstr(a)?.len() as u64,
            "strnlen" => { let mut k = 0; while k < b && self.read(a + k, 1)? != 0 { k += 1 } k }
            "memcpy" | "memmove" => { let v = self.bytes(b, c)?; self.write_n(a, &v)?; a }
            "mempcpy" => { let v = self.bytes(b, c)?; self.write_n(a, &v)?; a + c }
            "memset" => { if c > 1 << 24 { return Err(Stop::TooLong) } self.write_n(a, &vec![b as u8; c as usize])?; a }
            "bzero" | "explicit_bzero" => { if b > 1 << 24 { return Err(Stop::TooLong) } self.write_n(a, &vec![0; b as usize])?; a }
            "memcmp" | "bcmp" => { let (x, y) = (self.bytes(a, c)?, self.bytes(b, c)?); self.sign(order(&x, &y)) }
            "memchr" => { let mut k = 0; loop { if k == c { break 0 } if self.read(a + k, 1)? as u8 == b as u8 { break a + k } k += 1 } }
            "memrchr" => { let v = self.bytes(a, c)?; memchr::memrchr(b as u8, &v).map_or(0, |k| a + k as u64) }
            "rawmemchr" => { let mut k = a; while self.read(k, 1)? as u8 != b as u8 { k += 1 } k }
            "strcmp" | "strcoll" => { let (x, y) = self.pair(a, b, u64::MAX)?; self.sign(order(&x, &y)) }
            "strncmp" => { let (x, y) = self.pair(a, b, c)?; self.sign(order(&x, &y)) }
            "strcasecmp" | "strncasecmp" => { let (x, y) = (self.cstr(a)?, self.cstr(b)?); let k = if n == "strcasecmp" { usize::MAX } else { c.min(1 << 30) as usize }; let f = |v: Vec<u8>| -> Vec<u8> { v.into_iter().take(k).map(lower).collect() }; self.sign(order(&f(x), &f(y))) }
            "strchr" | "index" => { let mut v = self.cstr(a)?; v.push(0); memchr::memchr(b as u8, &v).map_or(0, |k| a + k as u64) }
            "strchrnul" => { let mut v = self.cstr(a)?; v.push(0); a + memchr::memchr(b as u8, &v).unwrap_or(v.len() - 1) as u64 }
            "strrchr" | "rindex" => { let mut v = self.cstr(a)?; v.push(0); memchr::memrchr(b as u8, &v).map_or(0, |k| a + k as u64) }
            "strstr" => { let (x, y) = (self.cstr(a)?, self.cstr(b)?); memchr::memmem::find(&x, &y).map_or(0, |k| a + k as u64) }
            "memmem" => { let (x, y) = (self.bytes(a, b)?, self.bytes(c, d)?); memchr::memmem::find(&x, &y).map_or(0, |k| a + k as u64) }
            "strspn" | "strcspn" | "strpbrk" => { let (x, y) = (self.cstr(a)?, self.cstr(b)?); let k = x.iter().position(|q| y.contains(q) != (n == "strspn")).unwrap_or(x.len()); if n == "strpbrk" { if k == x.len() { 0 } else { a + k as u64 } } else { k as u64 } }
            "strcpy" | "stpcpy" => { let mut v = self.cstr(b)?; v.push(0); self.write_n(a, &v)?; if n == "strcpy" { a } else { a + v.len() as u64 - 1 } }
            "strncpy" | "stpncpy" => { let mut v = vec![]; for k in 0..c.min(1 << 24) { let q = self.read(b + k, 1)? as u8; if q == 0 { break } v.push(q) } let l = v.len() as u64; v.resize(c.min(1 << 24) as usize, 0); self.write_n(a, &v)?; if n == "strncpy" { a } else { a + l } }
            "strcat" | "strncat" => { let l = self.cstr(a)?.len() as u64; let mut v = self.cstr(b)?; if n == "strncat" { v.truncate(c.min(1 << 24) as usize) } v.push(0); self.write_n(a + l, &v)?; a }
            "strdup" | "strndup" | "__strdup" => { let mut v = self.cstr(a)?; if n == "strndup" { v.truncate(b.min(1 << 24) as usize) } v.push(0); let p = self.alloc(v.len() as u64)?; self.write_n(p, &v)?; p }
            "malloc" | "_Znwm" | "_Znam" => self.alloc(a)?,
            "calloc" => { let t = a.checked_mul(b).ok_or(Stop::Unsupported("calloc overflow".into()))?; let p = self.alloc(t)?; self.write_n(p, &vec![0; t as usize])?; p }
            "aligned_alloc" | "memalign" if a <= 16 => self.alloc(b)?,
            "realloc" | "reallocarray" => {
                let t = if n == "realloc" { b } else { b.checked_mul(c).ok_or(Stop::Unsupported("reallocarray overflow".into()))? };
                let p = self.alloc(t)?;
                if a != 0 { let old = self.sizes.remove(&a).ok_or(Stop::Ended("realloc on memory it did not allocate".into()))?; let v = self.bytes(a, old.min(t))?; self.write_n(p, &v)?; self.unmap(a, old) }
                p
            }
            "free" | "_ZdlPv" | "_ZdlPvm" | "_ZdaPv" => { if a != 0 { let old = self.sizes.remove(&a).ok_or(Stop::Ended("free on memory it did not allocate".into()))?; self.unmap(a, old) } 0 }
            "malloc_usable_size" => self.sizes.get(&a).copied().unwrap_or(0),
            "__errno_location" => self.im.at.tls + PAGE + 0x100,
            // One machine, always the same: no files, nothing connected, one thread, the clock standing still.
            "open" | "openat" | "creat" | "__open_2" | "access" | "faccessat" | "stat" | "lstat" | "unlink" | "unlinkat" | "mkdir" | "rmdir" | "rename" | "link" | "symlink" | "readlink" | "chmod" | "chown" | "utimes" | "truncate" | "__xstat" | "__lxstat" | "realpath" | "opendir" | "fopen" | "freopen" | "dlopen" | "chdir" => { let e = self.im.at.tls + PAGE + 0x100; self.write(e, 4, 2)?; if matches!(n, "realpath" | "opendir" | "fopen" | "freopen" | "dlopen") { 0 } else { u64::MAX } }
            "close" | "read" | "pread" | "pwrite" | "lseek" | "fstat" | "__fxstat" | "fsync" | "fdatasync" | "ftruncate" | "fcntl" | "ioctl" | "fchmod" | "fchown" | "flock" | "lockf" | "isatty" | "socket" | "connect" | "bind" | "listen" | "accept" | "send" | "recv" | "poll" | "select" | "readv" | "writev" | "posix_fallocate" | "fallocate" => { let e = self.im.at.tls + PAGE + 0x100; self.write(e, 4, 9)?; if n == "isatty" { 0 } else if n == "posix_fallocate" { 9 } else { u64::MAX } }
            "mmap" => { let e = self.im.at.tls + PAGE + 0x100; self.write(e, 4, 12)?; u64::MAX } "munmap" | "msync" | "mprotect" | "madvise" | "mlock" | "munlock" => 0,
            "getdelim" | "getline" | "fgetc" | "getc" | "getchar" | "_IO_getc" | "getc_unlocked" | "ungetc" | "fseek" | "fseeko" | "ftell" | "ftello" => { let e = self.im.at.tls + PAGE + 0x100; self.write(e, 4, 9)?; u64::MAX } "fgets" | "fread" | "readdir" | "fdopen" | "popen" | "tmpfile" | "getservent" => 0, "getrusage" => { self.write_n(b, &[0; 144])?; 0 }
            "getpid" | "getppid" | "gettid" => 4242, "getuid" | "geteuid" | "getgid" | "getegid" => 1000, "sleep" | "usleep" | "nanosleep" | "sched_yield" | "fflush" | "sync" | "umask" | "setlocale" => 0, "sysconf" => if matches!(a as u32, 30) { 4096 } else { 1 }, "getpagesize" => 4096,
            "time" => { let t = 1_700_000_000; if a != 0 { self.write(a, 8, t)? } t } "clock" => 1000, "gettimeofday" | "clock_gettime" => { let p = if n == "clock_gettime" { b } else { a }; self.write(p, 8, 1_700_000_000)?; self.write(p + 8, 8, 123_456)?; 0 }
            "gmtime_r" | "localtime_r" if !self.im.narrow => { let t = self.read(a, 8)? as i64; let (d, s) = (t.div_euclid(86400), t.rem_euclid(86400)); if d.unsigned_abs() > 1 << 38 { self.write(self.im.at.tls + PAGE + 0x100, 4, 75)?; 0 } else {
                let z = d + 719_468; let era = z.div_euclid(146_097); let doe = z.rem_euclid(146_097); let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365; let doy = doe - (365 * yoe + yoe / 4 - yoe / 100); let mp = (5 * doy + 2) / 153; let day = doy - (153 * mp + 2) / 5 + 1; let mon = if mp < 10 { mp + 3 } else { mp - 9 }; let y = yoe + era * 400 + (mon <= 2) as i64;
                let leap = y % 4 == 0 && (y % 100 != 0 || y % 400 == 0); let yday = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334][mon as usize - 1] + day - 1 + (leap && mon > 2) as i64;
                for (i, v) in [s % 60, s / 60 % 60, s / 3600, day, mon - 1, y - 1900, (d + 4).rem_euclid(7), yday, 0, 0].iter().enumerate() { self.write(b + i as u64 * 4, 4, *v as u64)? } self.write(b + 40, 8, 0)?; self.write(b + 48, 8, 0)?; b } }
            "getenv" | "secure_getenv" | "dlsym" | "dlerror" | "dlclose" | "getlogin" | "ttyname" | "getpwnam" | "getpwuid" | "getgrnam" | "getgrgid" | "getcwd" | "textdomain" | "bindtextdomain" | "bind_textdomain_codeset" => 0, "gettext" => a, "dgettext" | "dcgettext" | "__dcgettext" | "__dgettext" => b,
            "signal" | "sigaction" | "sigprocmask" | "pthread_sigmask" | "alarm" | "setvbuf" | "setbuf" | "atexit" | "__cxa_atexit" | "tzset" | "srand" | "srandom" | "fclose" | "ferror" | "feof" | "clearerr" => 0, "pselect" | "ppoll" | "setitimer" | "getitimer" | "tcflow" | "tcflush" | "tcdrain" | "pathconf" | "fpathconf" | "getgroups" | "kill" | "tcgetattr" | "tcsetattr" | "tcgetpgrp" | "tcsetpgrp" | "getrlimit" | "setrlimit" | "iconv_open" | "pipe" | "dup" | "dup2" | "fork" | "waitpid" | "setpgid" | "fileno" | "getpeername" | "getsockname" | "setsockopt" | "getsockopt" | "shutdown" | "sigaltstack" => { let e = self.im.at.tls + PAGE + 0x100; self.write(e, 4, 1)?; u64::MAX }
            "sigemptyset" => { self.write_n(a, &[0; 128])?; 0 } "sigfillset" => { self.write_n(a, &[255; 128])?; 0 } "sigaddset" | "sigdelset" | "sigismember" => { let bit = (b as u32).wrapping_sub(1); if bit >= 64 { self.write(self.im.at.tls + PAGE + 0x100, 4, 22)?; u64::MAX } else { let v = self.read(a + bit as u64 / 8, 1)?; let m = 1 << (bit % 8); match n { "sigismember" => (v & m != 0) as u64, "sigaddset" => { self.write(a + bit as u64 / 8, 1, v | m)?; 0 } _ => { self.write(a + bit as u64 / 8, 1, v & !m)?; 0 } } } }
            "__ctype_get_mb_cur_max" => 1, "getdtablesize" => 1024, "__fdelt_chk" => if a < 1024 { a / 64 } else { return Err(Stop::Ended("__fdelt_chk".into())) }, "getpgrp" | "getpgid" | "getsid" | "setsid" => 4242,
            "strerror" => { let mut v = format!("Unknown error {}", a as i32).into_bytes(); v.push(0); let p = self.alloc(v.len() as u64)?; self.write_n(p, &v)?; p } "perror" => { let v = if a == 0 { vec![] } else { self.cstr(a)? }; self.out.extend(v); 0 }
            "fputs" => { let v = self.cstr(a)?; self.out.extend(v); 1 } "fputc" | "putc" | "_IO_putc" | "putc_unlocked" | "fputc_unlocked" => { self.out.push(a as u8); a & 0xff } "fwrite" | "fwrite_unlocked" => { let v = self.bytes(a, b.saturating_mul(c))?; self.out.extend(v); c }
            "wcslen" if !self.im.win => { let mut k = 0; while self.read(a + k * 4, 4)? != 0 { k += 1 } k } "wcschr" if !self.im.win => { let mut k = a; loop { let v = self.read(k, 4)?; if v == b as u32 as u64 { break k } if v == 0 { break 0 } k += 4 } } "wmemcpy" | "wmemmove" if !self.im.win => { let v = self.bytes(b, c.saturating_mul(4))?; self.write_n(a, &v)?; a }
            "pthread_key_create" => { self.write(a, 4, 1)?; 0 } "pthread_key_delete" | "pthread_setspecific" => 0, "pthread_getspecific" => 0,
            "pthread_self" => 0x4000, "pthread_mutexattr_init" | "pthread_mutexattr_settype" | "pthread_mutexattr_destroy" | "pthread_mutexattr_setpshared" | "pthread_mutex_trylock" | "pthread_cond_init" | "pthread_cond_signal" | "pthread_cond_broadcast" | "pthread_cond_destroy" | "pthread_attr_init" | "pthread_attr_destroy" | "pthread_attr_setdetachstate" | "pthread_join" | "pthread_detach" => 0, "pthread_create" => 11,
            "tolower" => if a < 256 { lower(a as u8) as u64 } else { a & 0xffff_ffff }, "toupper" => if a < 256 { (a as u8).to_ascii_uppercase() as u64 } else { a & 0xffff_ffff },
            "isalpha" => (a as u32 as u64) .min(256).pipe(|c| c < 256 && (c as u8).is_ascii_alphabetic()) as u64, "isdigit" => (a as u32 as u64).pipe(|c| c < 256 && (c as u8).is_ascii_digit()) as u64, "isalnum" => (a as u32 as u64).pipe(|c| c < 256 && (c as u8).is_ascii_alphanumeric()) as u64,
            "isspace" => (a as u32 as u64).pipe(|c| c == 32 || (9..=13).contains(&c)) as u64, "isupper" => (a as u32 as u64).pipe(|c| c < 256 && (c as u8).is_ascii_uppercase()) as u64, "islower" => (a as u32 as u64).pipe(|c| c < 256 && (c as u8).is_ascii_lowercase()) as u64,
            "isxdigit" => (a as u32 as u64).pipe(|c| c < 256 && (c as u8).is_ascii_hexdigit()) as u64, "isprint" => (a as u32 as u64).pipe(|c| (32..127).contains(&c)) as u64, "ispunct" => (a as u32 as u64).pipe(|c| c < 256 && (c as u8).is_ascii_punctuation()) as u64,
            "abs" => (a as i32).unsigned_abs() as u64, "labs" | "llabs" => (a as i64).unsigned_abs(),
            "htons" | "ntohs" => (a as u16).swap_bytes() as u64, "htonl" | "ntohl" => (a as u32).swap_bytes() as u64,
            "strtol" | "strtoll" | "__isoc23_strtol" | "__isoc23_strtoll" | "strtoul" | "strtoull" | "__isoc23_strtoul" | "__isoc23_strtoull" | "atoi" | "atol" | "atoll" => self.number(n, a, b, c)?,
            "__ctype_b_loc" | "__ctype_tolower_loc" | "__ctype_toupper_loc" => self.ctype(n)?,
            "puts" | "putchar" | "write" => { match n { "puts" => { let mut v = self.cstr(a)?; v.push(b'\n'); self.out.extend(v); 1 } "putchar" => { self.out.push(a as u8); a & 0xff } _ => { let v = self.bytes(b, c)?; self.out.extend(v); c } } }
            _ if MATH.contains(&n.strip_suffix('f').filter(|m| MATH.contains(m)).unwrap_or(n)) => {
                let one = !MATH.contains(&n); let m = if one { n.trim_end_matches('f') } else { n }; let w = if one { 4 } else { 8 }; let x86 = self.im.e.arch == Arch::X86; let arm = self.im.e.arch == Arch::Arm && self.im.e.hard_float();
                if self.im.narrow && !x86 && !arm { return Err(Stop::Unsupported(format!("library function {name}"))) }
                let sp = self.r[self.im.abi.sp]; let two = matches!(m, "pow" | "fmod" | "atan2" | "hypot" | "fmin" | "fmax" | "copysign");
                let (p, q) = if x86 { let at = sp + 4; (self.read(at, w)?, if two { self.read(at + w as u64, w)? } else { 0 }) } else if arm { ((self.x[0] >> 0) as u64, (self.x[0] >> (w * 8)) as u64) } else { (self.x[self.im.abi.fp[0]] as u64, self.x[self.im.abi.fp[1]] as u64) };
                let wide = |v: u64| if one { f32::from_bits(v as u32) as f64 } else { f64::from_bits(v) }; let (x, y) = (wide(p), wide(q));
                let v = match m { "sqrt" => x.sqrt(), "floor" => x.floor(), "ceil" => x.ceil(), "trunc" => x.trunc(), "rint" | "nearbyint" => x.round_ties_even(), "round" => x.round(), "fabs" => x.abs(), "exp" => x.exp(), "log" => x.ln(), "log2" => x.log2(), "log10" => x.log10(), "sin" => x.sin(), "cos" => x.cos(), "tan" => x.tan(), "atan" => x.atan(), "asin" => x.asin(), "acos" => x.acos(), "pow" => x.powf(y), "fmod" => x % y, "atan2" => x.atan2(y), "hypot" => x.hypot(y), "fmin" => x.min(y), "fmax" => x.max(y), _ => x.copysign(y) };
                if x86 { let st = crate::x86::ST as usize - 96; for i in (1..8).rev() { self.t[st + i] = self.t[st + i - 1] } self.t[st] = if one { (v as f32) as f64 } else { v }.to_bits() }
                else { let k = self.im.abi.fret; let b = if one { (v as f32).to_bits() as u128 } else { v.to_bits() as u128 }; let m = if one { u32::MAX as u128 } else { u64::MAX as u128 }; self.x[k] = if arm { self.x[k] & !m | b } else { b } }
                return Ok(());
            }
            "pthread_mutex_lock" | "pthread_mutex_unlock" | "pthread_mutex_init" | "pthread_mutex_destroy" | "pthread_rwlock_rdlock" | "pthread_rwlock_wrlock" | "pthread_rwlock_unlock" | "pthread_rwlock_init" | "pthread_rwlock_destroy" => 0,
            "pthread_once" => { if self.read(a, 4)? == 0 { self.write(a, 4, 2)?; self.callback(b, &[])?; } 0 }
            "bsearch" => {
                let cmp = self.arg(4)?;
                let (mut lo, mut hi) = (0, c);
                loop { if lo >= hi { break 0 } let m = (lo + hi) / 2; let p = b + m * d; match self.callback(cmp, &[a, p])? as i32 { 0 => break p, x if x < 0 => hi = m, _ => lo = m + 1 } }
            }
            "qsort" => {
                if b.saturating_mul(c) > 1 << 22 { return Err(Stop::TooLong) }
                let v = self.bytes(a, b * c)?;
                let tmp = self.put(&v)?;
                // qsort may leave equal items in any order, so the two runs settle ties differently.
                let mut ix: Vec<u64> = (0..b).collect();
                if self.fill != 0 { ix.reverse() }
                for i in 1..ix.len() { let mut j = i; while j > 0 && self.callback(d, &[tmp + ix[j - 1] * c, tmp + ix[j] * c])? as i32 > 0 { ix.swap(j - 1, j); j -= 1 } }
                let mut o = vec![];
                for k in ix { o.extend_from_slice(&v[(k * c) as usize..((k + 1) * c) as usize]) }
                self.write_n(a, &o)?;
                0
            }
            "snprintf" | "sprintf" | "printf" | "fprintf" | "dprintf" | "__fprintf_chk" | "__dprintf_chk" | "__snprintf_chk" | "__sprintf_chk" | "__printf_chk" => {
                let (fmt, first, room) = match n { _ if self.im.win => return Err(Stop::Unsupported(format!("library function {name} on Windows"))), "snprintf" => (c, 3, b), "sprintf" => (b, 2, u64::MAX), "printf" => (a, 1, 0), "__snprintf_chk" => (self.arg(4)?, 5, b), "__sprintf_chk" => (d, 4, c), "__fprintf_chk" | "__dprintf_chk" => (c, 3, 0), _ => (b, 2, 0) };
                let v = self.format(fmt, first)?;
                let len = v.len() as u64;
                if n.contains("snprintf") { if room > 0 { let mut w = v[..v.len().min(room as usize - 1)].to_vec(); w.push(0); self.write_n(a, &w)? } }
                else if n.contains("sprintf") { if len >= room { return Err(Stop::Ended("__chk_fail (buffer overflow detected)".into())) } let mut w = v; w.push(0); self.write_n(a, &w)? }
                else { self.out.extend(v) }
                len
            }
            "vprintf" | "vfprintf" | "__vfprintf_chk" | "__vprintf_chk" | "vsprintf" | "__vsprintf_chk" | "vsnprintf" | "__vsnprintf_chk" | "vasprintf" | "__vasprintf_chk" | "asprintf" | "__asprintf_chk" if self.im.e.arch == Arch::X64 && !self.im.win => {
                let (e4, e5) = (self.arg(4).unwrap_or(0), self.arg(5).unwrap_or(0));
                let (fmt, ap, room) = match n { "vprintf" => (a, b, 0), "vfprintf" | "vasprintf" => (b, c, 0), "__vfprintf_chk" | "__vasprintf_chk" => (c, d, 0), "__vprintf_chk" => (b, c, 0), "vsprintf" => (b, c, u64::MAX), "__vsprintf_chk" => (d, e4, c), "vsnprintf" => (c, d, b), "__vsnprintf_chk" => (e4, e5, b), "asprintf" => (b, 0, 0), _ => (c, 0, 0) };
                self.va = ap; let v = self.format(fmt, if n == "asprintf" { 2 } else { 3 }); self.va = 0; let v = v?; let len = v.len() as u64;
                if n.contains("snprintf") { if room > 0 { let mut w = v[..v.len().min(room as usize - 1)].to_vec(); w.push(0); self.write_n(a, &w)? } }
                else if n.contains("vsprintf") { if len >= room { return Err(Stop::Ended("__chk_fail (buffer overflow detected)".into())) } let mut w = v; w.push(0); self.write_n(a, &w)? }
                else if n.contains("asprintf") { let mut w = v; w.push(0); let p = self.alloc(len + 1)?; self.write_n(p, &w)?; self.write(a, 8, p)? } else { self.out.extend(v) }
                len
            }
            "mbstowcs" if !self.im.win => { let v = self.cstr(b)?; if !v.is_ascii() { let e = self.im.at.tls + PAGE + 0x100; self.write(e, 4, 84)?; u64::MAX } else if a == 0 { v.len() as u64 } else { for (k, x) in v.iter().chain([&0]).take(c as usize).enumerate() { self.write(a + k as u64 * 4, 4, *x as u64)? } (v.len() as u64).min(c) } }
            "wcstombs" if !self.im.win => { let mut v = vec![]; let mut k = b; loop { let x = self.read(k, 4)?; if x == 0 { break } if x > 127 { let e = self.im.at.tls + PAGE + 0x100; self.write(e, 4, 84)?; v.clear(); break } v.push(x as u8); k += 4 } if a != 0 { let mut w = v.clone(); w.push(0); w.truncate(c as usize); self.write_n(a, &w)? } v.len() as u64 }
            "abort" | "exit" | "_exit" | "__stack_chk_fail" | "__assert_fail" | "__chk_fail" | "_ZSt9terminatev" | "__cxa_throw" | "err" | "errx" => return Err(Stop::Ended(n.into())),
            _ => return Err(Stop::Unsupported(format!("library function {name}"))),
        };
        let n = if self.im.narrow { 0xffff_ffff } else { u64::MAX };
        self.r[self.im.abi.ret] = r & n;
        // A callee may leave anything in the scratch registers; code that relies on them is wrong.
        for k in self.im.abi.scratch { self.r[*k] = (0xdead_0000_dead_0000 | self.fill as u64) & n }
        if self.im.narrow && matches!(name, "strtoll" | "strtoull" | "atoll" | "llabs") { self.r[self.im.abi.ret + 1] = r >> 32 }
        Ok(())
    }
    /// Library comparisons promise only the sign, so give two different sizes on the two runs.
    fn sign(&self, v: u64) -> u64 { let v = v as i32; (if self.fill == 0 { v.signum() } else { v.signum() * 7 }) as u32 as u64 }
    fn pair(&mut self, a: u64, b: u64, n: u64) -> X<(Vec<u8>, Vec<u8>)> {
        let (mut x, mut y) = (vec![], vec![]);
        for k in 0..n.min(1 << 24) { let (p, q) = (self.read(a + k, 1)? as u8, self.read(b + k, 1)? as u8); if p != 0 { x.push(p) } if q != 0 { y.push(q) } if p != q { self.note(p as u64, q as u64) } if p != q || p == 0 { break } }
        Ok((x, y))
    }
    fn unmap(&mut self, a: u64, n: u64) { for p in a / PAGE..=(a + n.max(1) - 1) / PAGE { self.pages.remove(&p); } }
    fn number(&mut self, name: &str, a: u64, end: u64, base: u64) -> X<u64> {
        let s = self.cstr(a)?;
        let simple = name.starts_with('a');
        let mut b = if simple { 10 } else { base as u32 };
        let mut k = s.iter().position(|c| !(*c == 32 || (9..=13).contains(c))).unwrap_or(s.len());
        let neg = s.get(k) == Some(&b'-');
        if matches!(s.get(k), Some(b'-' | b'+')) { k += 1 }
        let hex = |k: usize| s.get(k) == Some(&b'0') && matches!(s.get(k + 1), Some(b'x' | b'X')) && s.get(k + 2).is_some_and(|c| c.is_ascii_hexdigit());
        if (b == 0 || b == 16) && hex(k) { k += 2; b = 16 } else if b == 0 { b = if s.get(k) == Some(&b'0') { 8 } else { 10 } }
        if !(2..=36).contains(&b) { return Err(Stop::Unsupported("strtol with an odd base".into())) }
        let (first, mut v, mut over) = (k, 0u128, false);
        while let Some(d) = s.get(k).and_then(|c| (*c as char).to_digit(b)) { v = v * b as u128 + d as u128; over |= v > u64::MAX as u128; v &= u64::MAX as u128 * 2 + 1; if over { v = u64::MAX as u128 } k += 1 }
        if !simple && end != 0 { self.write(end, self.ptr(), if k == first { a } else { a + k as u64 })? }
        let signed = !name.contains("toul");
        if self.im.narrow && !name.contains("oll") && !name.contains("oull") && name != "atoi" { let top = if signed { if neg { 1u128 << 31 } else { (1 << 31) - 1 } } else { u32::MAX as u128 }; if v > top { self.write(self.im.at.tls + PAGE + 0x100, 4, 34)?; return Ok(if signed && neg { 0x8000_0000 } else { top as u64 }) } }
        let r = if signed { if neg { if over || v > 1 << 63 { over = true; 1 << 63 } else { (v as u64).wrapping_neg() } } else if over || v >= 1 << 63 { over = true; i64::MAX as u64 } else { v as u64 } } else if over { u64::MAX } else if neg { (v as u64).wrapping_neg() } else { v as u64 };
        if over && !simple { self.write(self.im.at.tls + PAGE + 0x100, 4, 34)? }
        Ok(if name == "atoi" { r & 0xffff_ffff } else { r })
    }
    /// The next argument from a list handed on (`va_list`), x86-64 as Linux and macOS lay it out.
    fn taken(&mut self, float: bool) -> X<u64> {
        let ap = self.va; let (at, step, end) = if float { (4, 16, 176) } else { (0, 8, 48) }; let o = self.read(ap + at, 4)?;
        if o < end { let save = self.read(ap + 16, 8)?; let v = self.read(save + o, 8)?; self.write(ap + at, 4, o + step)?; Ok(v) } else { let o = self.read(ap + 8, 8)?; let v = self.read(o, 8)?; self.write(ap + 8, 8, o + 8)?; Ok(v) }
    }
    fn format(&mut self, fmt: u64, first: usize) -> X<Vec<u8>> {
        let f = self.cstr(fmt)?;
        let no = |s: &str| Stop::Unsupported(format!("printf format {s}"));
        let (mut o, mut k, mut gp, mut fp) = (vec![], 0, first, 0);
        let (word, aligned) = (self.ptr(), matches!(self.im.e.arch, Arch::Arm | Arch::Mips | Arch::Riscv32));
        // Apple's ARM64 puts every variable argument on the stack.
        let shift = if self.im.e.arch == Arch::Arm64 && self.im.e.format != "ELF" { 8 - first } else { 0 };
        macro_rules! next { () => {{ if self.va != 0 { self.taken(false)? } else { gp += 1; self.arg(gp - 1 + shift)? } }}; (8) => {{ if word == 8 { next!() } else { if aligned { gp = (gp + 1) & !1 } let (a, b) = (next!(), next!()); if self.im.e.be { a << 32 | b } else { b << 32 | a } } }}; }
        while k < f.len() {
            if f[k] != b'%' { o.push(f[k]); k += 1; continue }
            k += 1;
            let (mut left, mut zero, mut plus, mut space, mut alt) = (false, false, false, false, false);
            while let Some(c) = f.get(k) { match c { b'-' => left = true, b'0' => zero = true, b'+' => plus = true, b' ' => space = true, b'#' => alt = true, _ => break } k += 1 }
            let mut width = 0;
            if f.get(k) == Some(&b'*') { let w = next!() as i32; left |= w < 0; width = w.unsigned_abs() as usize; k += 1 } else { while let Some(c) = f.get(k).filter(|c| c.is_ascii_digit()) { width = width * 10 + (c - b'0') as usize; k += 1 } }
            let mut prec = None;
            if f.get(k) == Some(&b'.') { k += 1; let mut p = 0; if f.get(k) == Some(&b'*') { let w = next!() as i32; prec = (w >= 0).then_some(w as usize); k += 1 } else { while let Some(c) = f.get(k).filter(|c| c.is_ascii_digit()) { p = p * 10 + (c - b'0') as usize; k += 1 } prec = Some(p) } }
            let mut size = 4;
            loop { match f.get(k) { Some(b'z' | b't') => size = word, Some(b'j') => size = 8, Some(b'l') => size = if f.get(k + 1) == Some(&b'l') { k += 1; 8 } else { word }, Some(b'h') => size = if size == 2 { 1 } else { 2 }, Some(b'L') => return Err(no("%L")), _ => break } k += 1 }
            if width > 1 << 20 || prec.unwrap_or(0) > 1 << 20 { return Err(Stop::TooLong) }
            let c = *f.get(k).ok_or_else(|| no("ending in %"))?;
            k += 1;
            let (mut sign, mut body) = (String::new(), vec![]);
            match c {
                b'%' => { o.push(b'%'); continue }
                b'c' => { body.push(next!() as u8); zero = false }
                b's' => { let p = next!(); let v = if p == 0 { return Err(no("%s of a null pointer")) } else if let Some(n) = prec { let mut v = vec![]; for j in 0..n as u64 { let q = self.read(p + j, 1)? as u8; if q == 0 { break } v.push(q) } v } else { self.cstr(p)? }; body = v; zero = false }
                b'd' | b'i' => { let v = sx(if size == 8 { next!(8) } else { next!() }, size); if v < 0 { sign.push('-') } else if plus { sign.push('+') } else if space { sign.push(' ') } body = v.unsigned_abs().to_string().into_bytes() }
                b'u' | b'x' | b'X' | b'o' => { let v = if size == 8 { next!(8) } else { next!() } & mask(size); body = match c { b'u' => v.to_string(), b'x' => format!("{v:x}"), b'X' => format!("{v:X}"), _ => format!("{v:o}") }.into_bytes(); if alt && v != 0 { match c { b'x' => sign.push_str("0x"), b'X' => sign.push_str("0X"), b'o' => body.insert(0, b'0'), _ => {} } } }
                b'f' | b'F' => { let v = f64::from_bits(if self.va != 0 { self.taken(true)? } else if self.im.abi.vfp { fp += 1; self.x[self.im.abi.fp[(fp - 1).min(7)]] as u64 } else { next!(8) }); if fp > 8 || !v.is_finite() { return Err(no("%f of an unusual value")) } if v.is_sign_negative() { sign.push('-') } else if plus { sign.push('+') } else if space { sign.push(' ') } body = format!("{:.*}", prec.unwrap_or(6), v.abs()).into_bytes(); prec = None }
                _ => return Err(no(&format!("%{}", c as char))),
            }
            if matches!(c, b'd' | b'i' | b'u' | b'x' | b'X' | b'o') && let Some(p) = prec { zero = false; if p == 0 && body == b"0" { body.clear() } while body.len() < p { body.insert(0, b'0') } }
            let pad = width.saturating_sub(sign.len() + body.len());
            if !left && !zero { o.extend(std::iter::repeat_n(b' ', pad)) }
            o.extend(sign.bytes());
            if !left && zero { o.extend(std::iter::repeat_n(b'0', pad)) }
            o.extend(body);
            if left { o.extend(std::iter::repeat_n(b' ', pad)) }
        }
        Ok(o)
    }
    /// The three "C" locale character tables, laid out the way glibc does (indexable from -128 to 255).
    fn ctype(&mut self, n: &str) -> X<u64> {
        if self.ctype == 0 {
            let p = self.alloc(4096)?;
            for c in 0..256u32 {
                let ch = c as u8;
                let a = ch.is_ascii();
                let f = |b: bool, v: u64| if a && b { v } else { 0 };
                let bits = f(ch.is_ascii_uppercase(), 0x100) | f(ch.is_ascii_lowercase(), 0x200) | f(ch.is_ascii_alphabetic(), 0x400) | f(ch.is_ascii_digit(), 0x800) | f(ch.is_ascii_hexdigit(), 0x1000) | f(ch == 32 || (9..=13).contains(&ch), 0x2000) | f((32..127).contains(&ch), 0x4000) | f(ch.is_ascii_graphic(), 0x8000) | f(ch == 32 || ch == 9, 1) | f(ch.is_ascii_control(), 2) | f(ch.is_ascii_punctuation(), 4) | f(ch.is_ascii_alphanumeric(), 8);
                self.write(p + 256 + c as u64 * 2, 2, bits)?;
                self.write(p + 1024 + 512 + c as u64 * 4, 4, ch.to_ascii_lowercase() as u64)?;
                self.write(p + 2560 + 512 + c as u64 * 4, 4, ch.to_ascii_uppercase() as u64)?;
            }
            let q = self.alloc(32)?;
            let n = self.ptr(); self.write(q, n, p + 256)?; self.write(q + 8, n, p + 1536)?; self.write(q + 16, n, p + 3072)?;
            self.ctype = q;
        }
        Ok(self.ctype + match n { "__ctype_b_loc" => 0, "__ctype_tolower_loc" => 8, _ => 16 })
    }
}
trait Pipe: Sized { fn pipe<T>(self, f: impl FnOnce(Self) -> T) -> T { f(self) } }
impl Pipe for u64 {}
