//! One view of an instruction for every processor: how long it is, where it goes next, what address
//! it refers to and what it leaves in a register. Processors with fixed-size instructions build an
//! address in steps, so registers are tracked through each function and across forward branches.
use crate::{elf::{Arch, Elf, Fix, Func}, scan::Kind};
use iced_x86::{Decoder, DecoderOptions, FlowControl, Instruction, Mnemonic, OpKind, Register};
use std::collections::{BTreeMap};
use crate::fast::{HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow { Next, Branch, Jump, Call, IndJump, IndCall, Ret, Stop }
/// A register that now holds a known value; `addr` when that value is an address in the program.
#[derive(Clone, Copy, Debug)]
pub struct Set { pub reg: u8, pub val: u64, pub addr: bool }
#[derive(Clone, Copy, Debug)]
pub struct Ins {
    pub ip: u64, pub len: u32, pub flow: Flow,
    refs: [(u64, Kind); 3], n: usize,
    pub set: Option<Set>,
    /// What changes when the program is linked elsewhere: byte ranges on x86, bits of the word elsewhere.
    pub zx: [(u8, u8); 2], pub zap: u32, pub zap_always: bool,
}
impl Ins {
    fn new(ip: u64) -> Ins { Ins { ip, len: 4, flow: Flow::Next, refs: [(0, Kind::Addr); 3], n: 0, set: None, zx: [(0, 0); 2], zap: 0, zap_always: false } }
    pub fn refs(&self) -> &[(u64, Kind)] { &self.refs[..self.n] }
    fn to(&mut self, t: u64, k: Kind) { if self.n < 3 && !self.refs().contains(&(t, k)) { self.refs[self.n] = (t, k); self.n += 1 } }
    fn go(&mut self, f: Flow, t: u64) { self.flow = f; self.to(t, match f { Flow::Call => Kind::Call, Flow::Jump => Kind::Jump, _ => Kind::Branch }) }
    pub fn next(&self) -> u64 { self.ip + self.len as u64 }
}
fn sx(v: u64, bits: u32) -> u64 { let s = 64 - bits; (((v << s) as i64) >> s) as u64 }

#[derive(Clone, Copy, PartialEq)]
enum V { No, Num(u64), Addr(u64), Page(u64), Slot(u64) }
/// What is known about the registers. `Page` is half an address, `Slot` a pointer loaded from a known place.
#[derive(Clone)]
struct St { r: [V; 32], stack: Vec<(u32, V)>, got: u32 }
impl St {
    fn meet(&mut self, o: &St) { for (a, b) in self.r.iter_mut().zip(&o.r) { if *a != *b { *a = V::No } } self.stack.retain(|x| o.stack.contains(x)); self.got &= o.got }
    fn val(&self, r: usize) -> Option<u64> { match self.r[r] { V::Num(v) | V::Addr(v) | V::Page(v) => Some(v), _ => None } }
    fn addr(&self, r: usize) -> Option<u64> { match self.r[r] { V::Addr(v) | V::Page(v) => Some(v), _ => None } }
}

/// Decodes forward through one function.
pub struct Cur<'a> { e: &'a Elf, arch: Arch, pub thumb: bool, st: St, at: HashMap<u64, St>, dead: bool, late: Option<(u64, bool)>, home: u32, pinned: V }
impl<'a> Cur<'a> {
    pub fn new(e: &'a Elf, f: Func) -> Self {
        let mut c = Cur { e, arch: e.arch, thumb: f.thumb, st: St { r: [V::No; 32], stack: vec![], got: 0 }, at: HashMap::default(), dead: false, late: None, home: 0, pinned: V::No };
        match c.arch { Arch::Mips => { c.st.r[0] = V::Num(0); c.st.r[25] = V::Addr(f.start) } Arch::Ppc64 => { if let Some(g) = e.secs.iter().find(|s| s.name == ".got") { c.pinned = V::Addr(g.va + 0x8000); c.st.r[2] = c.pinned } } Arch::Riscv64 | Arch::Riscv32 => { c.st.r[0] = V::Num(0); if let Some(g) = gp(e) { c.pinned = V::Addr(g); c.st.r[3] = c.pinned } } _ => {} }
        c
    }
    /// Is this loaded word a pointer? In a program that can load anywhere, only if the loader adjusts it.
    fn ptr(&self, slot: u64) -> Option<u64> {
        let f = self.e.fixups();
        match f.binary_search_by_key(&slot, |x| x.0) { Ok(i) => match &f[i].1 { Fix::Ptr(p) => Some(*p), _ => None }, Err(_) if self.e.pie && self.arch != Arch::Mips => None, Err(_) => self.e.off(slot).and_then(|o| self.e.word(o).ok()).filter(|v| self.e.mapped(*v & !1)) }
    }
    /// A pointer-sized load from a known address.
    fn load(&mut self, i: &mut Ins, r: usize, a: u64, full: bool) {
        self.st.r[r] = if !full { V::No } else if let Some(p) = self.ptr(a).filter(|_| self.fixed_slot(a)) { i.to(p, Kind::Addr); V::Addr(p) } else { V::Slot(a) };
    }
    /// Only tables the loader fills and then leaves alone hold the same pointer for the whole run.
    fn fixed_slot(&self, a: u64) -> bool { self.e.secs.iter().find(|s| a >= s.va && s.va != 0 && a - s.va < s.len as u64).map_or_else(|| self.e.is_code(a), |s| s.name.contains("got") || s.name.contains("rodata") || s.name.starts_with(".rdata") || s.name == ".idata" || s.name.starts_with(".text") || s.name.contains("rel.ro") || s.name == "__const") }
    fn put(&mut self, i: &mut Ins, r: usize, v: V) { self.st.r[r] = v; match v { V::Num(x) => i.set = Some(Set { reg: r as u8, val: x, addr: false }), V::Addr(x) => i.set = Some(Set { reg: r as u8, val: x, addr: true }), _ => {} } }
    /// A complete constant: an address only where addresses are fixed in advance.
    fn num(&self, v: u64) -> V { if !self.e.pie && v > 0xfff && self.e.mapped(v & !(self.arch == Arch::Arm) as u64) { V::Addr(v) } else { V::Num(v) } }
    fn sum(&mut self, i: &mut Ins, d: usize, a: V, k: u64) {
        let w = if self.arch.ptr() == 4 { 0xffff_ffff } else { u64::MAX };
        let v = match a { V::Page(p) | V::Addr(p) => { let t = p.wrapping_add(k) & w; i.to(t, Kind::Addr); V::Addr(t) } V::Num(p) => { let v = self.num(p.wrapping_add(k) & w); if let V::Addr(t) = v { i.to(t, Kind::Addr) } v } _ => V::No };
        self.put(i, d, v)
    }
    fn indirect(&mut self, i: &mut Ins, r: usize, call: bool) {
        i.flow = if call { Flow::IndCall } else { Flow::IndJump };
        match self.st.r[r] { V::Addr(t) | V::Page(t) => i.to(t & !(self.arch == Arch::Arm) as u64, if call { Kind::Call } else { Kind::Jump }), V::Slot(s) => i.to(s, if call { Kind::Call } else { Kind::Jump }), _ => {} }
    }
    fn clobber(&mut self, from: usize, to: usize) { for r in &mut self.st.r[from..=to] { *r = V::No } }
    fn mem(&mut self, i: &mut Ins, base: usize, off: u64) -> Option<u64> { let a = self.st.addr(base)?.wrapping_add(off) & if self.arch.ptr() == 4 { 0xffff_ffff } else { u64::MAX }; i.to(a, Kind::Addr); Some(a) }

    /// Decode the instruction at `ip`. None at the end of the code or on bytes that are not an instruction.
    pub fn step(&mut self, ip: u64) -> Option<Ins> {
        if self.arch.x86() { return self.x86(ip) }
        // Registers known on both ways into this point stay known.
        if let Some(s) = self.at.remove(&ip) { if self.dead { self.st = s } else { self.st.meet(&s) } self.dead = false }
        let mut i = Ins::new(ip);
        let b = self.e.slice(ip, ip + 4)?;
        let had = self.late.take();
        match self.arch {
            Arch::Arm64 => self.a64(u32::from_le_bytes(b.try_into().ok()?), &mut i),
            Arch::Riscv64 | Arch::Riscv32 => { let h = u16::from_le_bytes(b.get(..2)?.try_into().ok()?); if h & 3 == 3 { self.rv(u32::from_le_bytes(b.try_into().ok()?), &mut i) } else { i.len = 2; self.rvc(h, &mut i) } self.st.r[0] = V::Num(0); if self.pinned != V::No { self.st.r[3] = self.pinned } }
            Arch::Arm if self.thumb => { let h = u16::from_le_bytes(b.get(..2)?.try_into().ok()?); if h >> 11 >= 0x1d { self.t32(h, u16::from_le_bytes(b.get(2..4)?.try_into().ok()?), &mut i) } else { i.len = 2; self.t16(h, &mut i) } }
            Arch::Ppc | Arch::Ppc64 => { let w: [u8; 4] = b.try_into().ok()?; self.lifted(if self.e.be { u32::from_be_bytes(w) } else { u32::from_le_bytes(w) }, &mut i) }
            Arch::Arm => self.a32(u32::from_le_bytes(b.try_into().ok()?), &mut i),
            _ => { let w: [u8; 4] = b.try_into().ok()?; self.mips(if self.e.be { u32::from_be_bytes(w) } else { u32::from_le_bytes(w) }, &mut i); self.st.r[0] = V::Num(0); if self.pinned != V::No { self.st.r[28] = self.pinned } }
        }
        if self.arch == Arch::Ppc64 && self.pinned != V::No { self.st.r[2] = self.pinned }
        let fwd = |c: &mut Self, t: u64| if t > ip && t - ip < 1 << 20 { let s = c.st.clone(); c.at.entry(t).and_modify(|o| o.meet(&s)).or_insert(s); };
        if self.arch == Arch::Mips {
            // The instruction after a branch runs before the branch takes effect.
            if let Some((t, end)) = had { if t != 0 { fwd(self, t) } if end { self.dead = true } }
            let t = if matches!(i.flow, Flow::Branch | Flow::Jump) { i.refs[0].0 } else { 0 };
            if i.flow != Flow::Next { self.late = Some((t, matches!(i.flow, Flow::Jump | Flow::IndJump | Flow::Ret))) }
        } else {
            if matches!(i.flow, Flow::Branch | Flow::Jump) { fwd(self, i.refs[0].0) }
            if matches!(i.flow, Flow::Jump | Flow::IndJump | Flow::Ret | Flow::Stop) { self.dead = true }
        }
        Some(i)
    }

    fn a64(&mut self, w: u32, i: &mut Ins) {
        let (pc, x) = (i.ip, w as u64);
        let f = |hi: u32, lo: u32| (x >> lo) & ((1 << (hi - lo + 1)) - 1);
        let (rd, rn) = ((w & 31) as usize, (w >> 5 & 31) as usize);
        let br = |bits: u64, n: u32| pc.wrapping_add(sx(bits, n) << 2);
        if w & 0x7c00_0000 == 0x1400_0000 { i.zap = 0x03ff_ffff; i.go(if w >> 31 != 0 { Flow::Call } else { Flow::Jump }, br(f(25, 0), 26)); if w >> 31 != 0 { self.clobber(0, 18); self.st.r[30] = V::No } return }
        if w & 0xff00_0000 == 0x5400_0000 || w & 0x7e00_0000 == 0x3400_0000 { return i.go(Flow::Branch, br(f(23, 5), 19)) }
        if w & 0x7e00_0000 == 0x3600_0000 { return i.go(Flow::Branch, br(f(18, 5), 14)) }
        if w & 0xfe00_0000 == 0xd600_0000 { match w >> 21 & 15 { 0 | 8 => self.indirect(i, rn, false), 1 | 9 => { self.indirect(i, rn, true); self.clobber(0, 18) } _ => i.flow = Flow::Ret } return }
        if w & 0xffe0_001f == 0xd420_0000 || w >> 16 == 0 { i.flow = Flow::Stop; return }
        if w & 0xff00_0000 == 0xd400_0000 { self.clobber(0, 1); return }
        if w & 0xffc0_0000 == 0xd500_0000 { if w & 0x0020_0000 != 0 { self.st.r[rd] = V::No } return }
        if w & 0x1f00_0000 == 0x1000_0000 {
            i.zap = 0x60ff_ffe0; i.zap_always = true;
            let imm = sx(f(23, 5) << 2 | f(30, 29), 21);
            if w >> 31 == 0 { let t = pc.wrapping_add(imm); i.to(t, Kind::Addr); self.put(i, rd, V::Addr(t)) } else { self.st.r[rd] = V::Page((pc & !0xfff).wrapping_add(imm << 12)) }
            return;
        }
        if w & 0x1f00_0000 == 0x1100_0000 { // add, sub with a constant
            let k = f(21, 10) << if w >> 22 & 1 != 0 { 12 } else { 0 };
            let k = if w >> 30 & 1 != 0 { k.wrapping_neg() } else { k };
            if rn == 31 || w >> 31 == 0 { if rd != 31 { self.st.r[rd] = V::No } return }
            if w >> 29 & 1 != 0 && rd == 31 { return }
            if matches!(self.st.r[rn], V::Page(_)) { i.zap = 0x003f_fc00 }
            let a = self.st.r[rn];
            if rd != 31 { self.sum(i, rd, a, k) }
            return;
        }
        if w & 0x1f80_0000 == 0x1280_0000 { // movn, movz, movk
            let (s, k) = (f(22, 21) * 16, f(20, 5));
            let v = match w >> 29 & 3 { 0 => !(k << s), 2 => k << s, _ => match self.st.val(rd) { Some(o) => o & !(0xffff << s) | k << s, None => { self.st.r[rd] = V::No; return } } };
            let v = self.num(if w >> 31 != 0 { v } else { v & 0xffff_ffff });
            if let V::Addr(t) = v { i.zap = 0x001f_ffe0; i.to(t, Kind::Addr) }
            return self.put(i, rd, v);
        }
        if w & 0x7fe0_ffe0 == 0x2a00_03e0 { let v = self.st.r[(w >> 16 & 31) as usize]; let v = if w >> 31 == 0 && !matches!(v, V::Num(_)) { V::No } else { v }; if rd != 31 { self.st.r[rd] = if w >> 16 & 31 == 31 { V::Num(0) } else { v } } return }
        if w & 0x3b00_0000 == 0x1800_0000 { // load from a literal pool
            let t = br(f(23, 5), 19);
            i.zap = 0x00ff_ffe0;
            i.to(t, Kind::Addr);
            if w >> 26 & 1 == 0 && w >> 30 != 3 { if w >> 30 == 1 { if let Some(p) = self.ptr(t) { i.to(p, Kind::Addr); return self.put(i, rd, V::Addr(p)) } } self.st.r[rd] = V::No }
            return;
        }
        let v = w >> 26 & 1 != 0;
        if w & 0x3b00_0000 == 0x3900_0000 { // load or store at base + constant
            let (size, opc) = (w >> 30, w >> 22 & 3);
            let scale = if v && opc & 2 != 0 { 4 } else { size };
            if matches!(self.st.r[rn], V::Page(_)) { i.zap = 0x003f_fc00 }
            let a = self.mem(i, rn, f(21, 10) << scale);
            if !v && opc != 0 && !(size == 3 && opc == 2) { match a { Some(a) => self.load(i, rd, a, size == 3), None => self.st.r[rd] = V::No } }
            return;
        }
        if w & 0x3b00_0000 == 0x3800_0000 {
            let opc = w >> 22 & 3;
            let mode = if w >> 21 & 1 != 0 { 9 } else { w >> 10 & 3 };
            let a = if mode == 0 || mode == 3 { self.mem(i, rn, sx(f(20, 12), 9)) } else if mode == 1 { self.mem(i, rn, 0) } else { None };
            if mode == 1 || mode == 3 { if rn != 31 { self.st.r[rn] = V::No } }
            if !v && (opc != 0 || (mode == 9 && w >> 10 & 3 == 0)) { match a { Some(a) if mode == 0 => self.load(i, rd, a, w >> 30 == 3 && opc == 1), _ => self.st.r[rd] = V::No } }
            return;
        }
        if w & 0x3a00_0000 == 0x2800_0000 { // pairs
            let scale = if v { 2 + (w >> 30) } else { 2 + (w >> 31) };
            let mode = w >> 23 & 3;
            self.mem(i, rn, if mode == 1 { 0 } else { sx(f(21, 15), 7) << scale });
            if mode & 1 != 0 && rn != 31 { self.st.r[rn] = V::No }
            if !v && w >> 22 & 1 != 0 { self.st.r[rd] = V::No; self.st.r[(w >> 10 & 31) as usize] = V::No }
            return;
        }
        if w & 0x3f00_0000 == 0x0800_0000 { self.mem(i, rn, 0); self.st.r[rd] = V::No; self.st.r[(w >> 16 & 31) as usize] = V::No; return }
        if w >> 25 & 7 == 7 { // vector and floating point: only a few write an ordinary register
            let gp = (w & 0x5f20_fc00 == 0x1e20_0000 && matches!(w >> 16 & 7, 0 | 1 | 4 | 5 | 6)) || w & 0xbfe0_fc00 == 0x0e00_3c00 || w & 0xbfe0_fc00 == 0x0e00_2c00;
            if !gp { return }
        }
        if w >> 25 & 5 == 4 { return } // other vector loads and stores
        if w & 0x1fe0_0000 == 0x0b00_0000 && w & 0xfc00 == 0 && rd != 31 && let (Some(a), Some(b)) = (self.st.addr(rn), self.st.val((w >> 16 & 31) as usize)) { let _ = a; let base = self.st.r[rn]; return self.sum(i, rd, base, b) }
        if rd != 31 { self.st.r[rd] = V::No }
    }

    fn rv(&mut self, w: u32, i: &mut Ins) {
        let (rd, r1, f3) = ((w >> 7 & 31) as usize, (w >> 15 & 31) as usize, w >> 12 & 7);
        let imm = sx((w >> 20) as u64, 12);
        match w & 0x7f {
            0x37 => { i.zap = 0xffff_f000; let v = sx((w & 0xffff_f000) as u64, 32) & if self.arch.ptr() == 4 { 0xffff_ffff } else { u64::MAX }; self.st.r[rd] = if !self.e.pie && self.e.segs.iter().any(|s| v.wrapping_add(0x800) >= s.va && v < s.va + s.mem + 0x800) { V::Page(v) } else { V::Num(v) } }
            0x17 => { i.zap = 0xffff_f000; i.zap_always = true; let v = i.ip.wrapping_add(sx((w & 0xffff_f000) as u64, 32)) & if self.arch.ptr() == 4 { 0xffff_ffff } else { u64::MAX }; self.st.r[rd] = V::Page(v) }
            0x13 if f3 == 0 => { if matches!(self.st.r[r1], V::Page(_)) || r1 == 3 { i.zap = 0xfff0_0000 } let a = self.st.r[r1]; if r1 == 2 { self.st.r[rd] = V::No } else { self.sum(i, rd, a, imm) } }
            0x03 | 0x07 => { if matches!(self.st.r[r1], V::Page(_)) || r1 == 3 { i.zap = 0xfff0_0000 } let a = self.mem(i, r1, imm); if w & 0x7f == 3 { match a { Some(a) => self.load(i, rd, a, f3 == if self.arch.ptr() == 8 { 3 } else { 2 }), None => self.st.r[rd] = V::No } } }
            0x23 | 0x27 => { if matches!(self.st.r[r1], V::Page(_)) || r1 == 3 { i.zap = 0xfe00_0f80 } self.mem(i, r1, sx((w >> 25 << 5 | w >> 7 & 31) as u64, 12)); }
            0x6f => { i.zap = 0xffff_f000; let o = sx(((w >> 31) << 20 | (w >> 12 & 0xff) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 0x3ff) << 1) as u64, 21); self.link(i, rd, i.ip.wrapping_add(o)) }
            0x67 => {
                if matches!(self.st.r[r1], V::Page(_)) { i.zap = 0xfff0_0000 }
                match self.st.r[r1] { V::Page(p) | V::Addr(p) if r1 != 0 => { let t = p.wrapping_add(imm) & if self.arch.ptr() == 4 { 0xffff_fffe } else { !1 }; self.link(i, rd, t); }
                    V::Slot(_) => { self.indirect(i, r1, rd == 1 || rd == 5); if rd == 1 { self.after_call() } }
                    _ => i.flow = if rd == 0 && (r1 == 1 || r1 == 5) { Flow::Ret } else if rd == 0 { Flow::IndJump } else { self.after_call(); Flow::IndCall } }
            }
            0x63 => i.go(Flow::Branch, i.ip.wrapping_add(sx(((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 0x3f) << 5 | (w >> 8 & 15) << 1) as u64, 13))),
            0x33 if w >> 25 == 0 && f3 == 0 => { let r2 = (w >> 20 & 31) as usize; self.add2(i, rd, r1, r2) }
            0x73 if w == 0x0010_0073 || w == 0xc000_1073 => i.flow = Flow::Stop,
            0x0f => {}
            0x53 => if matches!(w >> 27, 0x14 | 0x18 | 0x1c) { self.st.r[rd] = V::No },
            0x43 | 0x47 | 0x4b | 0x4f => {}
            _ => self.st.r[rd] = V::No,
        }
    }
    fn add2(&mut self, i: &mut Ins, d: usize, a: usize, b: usize) { match (self.st.r[a], self.st.r[b]) { (x @ (V::Addr(_) | V::Page(_)), V::Num(k)) => self.sum(i, d, x, k), (V::Num(k), x @ (V::Addr(_) | V::Page(_))) => self.sum(i, d, x, k), _ => self.st.r[d] = V::No } }
    fn after_call(&mut self) { let keep = self.st.r[2]; let _ = keep; for r in [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31] { self.st.r[r] = V::No } }
    fn link(&mut self, i: &mut Ins, rd: usize, t: u64) { let t = if self.arch.ptr() == 4 { t & 0xffff_ffff } else { t }; if rd == 0 { i.go(Flow::Jump, t) } else { i.go(Flow::Call, t); if rd == 1 { self.after_call() } else { self.st.r[rd] = V::No } } }
    fn rvc(&mut self, h: u16, i: &mut Ins) {
        let w = h as u32;
        let b = |hi: u32, lo: u32| w >> lo & ((1 << (hi - lo + 1)) - 1);
        let (rd, r2) = (b(11, 7) as usize, b(6, 2) as usize);
        let (d3, s3) = (b(4, 2) as usize + 8, b(9, 7) as usize + 8);
        let wide = self.arch.ptr() == 8;
        let i6 = sx((b(12, 12) << 5 | b(6, 2)) as u64, 6);
        let uw = (b(5, 5) << 6 | b(12, 10) << 3 | b(6, 6) << 2) as u64;
        let ud = (b(6, 5) << 6 | b(12, 10) << 3) as u64;
        let cj = || sx((b(12, 12) << 11 | b(8, 8) << 10 | b(10, 9) << 8 | b(6, 6) << 7 | b(7, 7) << 6 | b(2, 2) << 5 | b(11, 11) << 4 | b(5, 3) << 1) as u64, 12);
        if w == 0 { i.flow = Flow::Stop; return }
        match (w & 3, w >> 13) {
            (0, 0) => self.st.r[d3] = V::No,
            (0, 2) => { let a = self.mem(i, s3, uw); match a { Some(a) => self.load(i, d3, a, !wide), None => self.st.r[d3] = V::No } }
            (0, 3) if wide => { let a = self.mem(i, s3, ud); match a { Some(a) => self.load(i, d3, a, true), None => self.st.r[d3] = V::No } }
            (0, 1 | 5) => { self.mem(i, s3, ud); }
            (0, 6) => { self.mem(i, s3, uw); }
            (0, 7) | (0, 3) => { self.mem(i, s3, if wide { ud } else { uw }); }
            (1, 0) => { let a = self.st.r[rd]; if rd != 0 { self.sum(i, rd, a, i6) } }
            (1, 1) if !wide => { i.zap = 0x1ffc; self.link(i, 1, i.ip.wrapping_add(cj())) }
            (1, 1) => self.st.r[rd] = V::No,
            (1, 2) => { let v = V::Num(i6); self.put(i, rd, v) }
            (1, 3) => if rd != 2 { i.zap = 0x107c; let v = sx((b(12, 12) << 17 | b(6, 2) << 12) as u64, 18); self.st.r[rd] = if !self.e.pie && self.e.segs.iter().any(|s| v.wrapping_add(0x800) >= s.va && v < s.va + s.mem + 0x800) { V::Page(v) } else { V::Num(v) } },
            (1, 4) => self.st.r[s3] = V::No,
            (1, 5) => { i.zap = 0x1ffc; i.go(Flow::Jump, i.ip.wrapping_add(cj())) }
            (1, 6 | 7) => i.go(Flow::Branch, i.ip.wrapping_add(sx((b(12, 12) << 8 | b(6, 5) << 6 | b(2, 2) << 5 | b(11, 10) << 3 | b(4, 3) << 1) as u64, 9))),
            (2, 0 | 2) => self.st.r[rd] = V::No,
            (2, 3) => if wide { self.st.r[rd] = V::No },
            (2, 4) => match (b(12, 12), rd, r2) {
                (0, _, 0) => if rd == 1 || rd == 5 { i.flow = Flow::Ret } else { self.indirect(i, rd, false) },
                (0, ..) => { let v = self.st.r[r2]; self.st.r[rd] = v }
                (_, 0, 0) => i.flow = Flow::Stop,
                (_, _, 0) => { self.indirect(i, rd, true); self.after_call() }
                _ => self.add2(i, rd, rd, r2),
            },
            _ => {}
        }
    }

    fn arm_lit(&mut self, i: &mut Ins, r: usize, a: u64) {
        i.to(a, Kind::Addr);
        if r == 15 { i.flow = Flow::IndJump; if let Some(p) = self.ptr(a) { i.to(p & !1, Kind::Jump) } return }
        if let Some(p) = self.ptr(a) { i.to(p, Kind::Addr); return self.put(i, r, V::Addr(p)) }
        let v = self.e.off(a).and_then(|o| self.e.u32(o).ok());
        match v { Some(v) => self.put(i, r, V::Num(v as u64)), None => self.st.r[r] = V::No }
    }
    fn plus_pc(&mut self, i: &mut Ins, d: usize, v: V, pc: u64) { if d == 15 { i.flow = Flow::IndJump; return } match v { V::Num(k) => { let t = pc.wrapping_add(k) & 0xffff_ffff; i.to(t, Kind::Addr); self.put(i, d, V::Addr(t)) } _ => self.st.r[d] = V::No } }
    fn arm_call(&mut self) { self.clobber(0, 3); self.st.r[12] = V::No; self.st.r[14] = V::No }
    fn t16(&mut self, h: u16, i: &mut Ins) {
        let w = h as u32;
        let (d, n, m8) = ((w & 7) as usize, (w >> 3 & 7) as usize, (w >> 8 & 7) as usize);
        let pc = i.ip + 4;
        match w >> 11 {
            0..=2 => self.st.r[d] = if w == 0 { V::No } else if w >> 6 == 0 { self.st.r[n] } else { V::No },
            3 => { let k = (w >> 6 & 7) as u64; let a = self.st.r[n]; match w >> 9 & 3 { 2 => self.sum(i, d, a, k), 3 => self.sum(i, d, a, k.wrapping_neg()), _ => self.st.r[d] = V::No } }
            4 => { let v = V::Num((w & 255) as u64); self.put(i, m8, v) }
            5 => {}
            6 | 7 => { let k = (w & 255) as u64; let a = self.st.r[m8]; self.sum(i, m8, a, if w >> 11 == 6 { k } else { k.wrapping_neg() }) }
            8 if w >> 10 == 0x10 => if !matches!(w >> 6 & 15, 8 | 10 | 11) { self.st.r[d] = V::No },
            8 => {
                let (rd, rm) = ((w & 7 | w >> 4 & 8) as usize, (w >> 3 & 15) as usize);
                match w >> 8 & 3 {
                    0 => { if rm == 15 { let v = self.st.r[rd]; self.plus_pc(i, rd, v, pc) } else if rd == 15 { i.flow = Flow::IndJump } else { self.st.r[rd] = V::No } }
                    1 => {}
                    2 => if rd == 15 { if rm == 14 { i.flow = Flow::Ret } else { self.indirect(i, rm, false) } } else { let v = self.st.r[rm]; self.st.r[rd] = v },
                    _ => if w >> 7 & 1 != 0 { self.indirect(i, rm, true); self.arm_call() } else if rm == 14 { i.flow = Flow::Ret } else { self.indirect(i, rm, false) },
                }
            }
            9 => self.arm_lit(i, m8, (pc & !3) + (w & 255) as u64 * 4),
            10 | 11 => { // register offset
                let m = (w >> 6 & 7) as usize;
                let a = match (self.st.r[n], self.st.r[m]) { (V::Addr(a), V::Num(k)) | (V::Num(k), V::Addr(a)) => { let t = a.wrapping_add(k) & 0xffff_ffff; i.to(t, Kind::Addr); Some(t) } _ => None };
                if w >> 9 & 7 >= 3 { match a { Some(a) => self.load(i, d, a, w >> 9 & 7 == 4), None => self.st.r[d] = V::No } }
            }
            12..=17 => {
                let (scale, load) = match w >> 11 { 12 => (2, false), 13 => (2, true), 14 => (0, false), 15 => (0, true), 16 => (1, false), _ => (1, true) };
                let a = self.mem(i, n, ((w >> 6 & 31) as u64) << scale);
                if load { match a { Some(a) => self.load(i, d, a, scale == 2), None => self.st.r[d] = V::No } }
            }
            18 => {}
            19 => self.st.r[m8] = V::No,
            20 => { let t = (pc & !3) + (w & 255) as u64 * 4; i.to(t, Kind::Addr); self.put(i, m8, V::Addr(t)) }
            21 => self.st.r[m8] = V::No,
            22 | 23 => {
                if w & 0xf500 == 0xb100 { i.go(Flow::Branch, pc + ((w >> 9 & 1) << 6 | (w >> 3 & 31) << 1) as u64) }
                else if w & 0xff00 == 0xbd00 { i.flow = Flow::Ret } else if w & 0xfe00 == 0xbc00 { for r in 0..8 { if w >> r & 1 != 0 { self.st.r[r] = V::No } } }
                else if w & 0xff00 == 0xbe00 { i.flow = Flow::Stop } else if matches!(w >> 8, 0xb2 | 0xba) { self.st.r[d] = V::No }
            }
            24 => {}
            25 => { self.st.r[m8] = V::No; for r in 0..8 { if w >> r & 1 != 0 { self.st.r[r] = V::No } } }
            26 | 27 => match w >> 8 & 15 { 14 => i.flow = Flow::Stop, 15 => self.arm_call(), _ => i.go(Flow::Branch, pc.wrapping_add(sx((w & 255) as u64, 8) << 1)) },
            _ => { i.zap = 0x7ff; i.go(Flow::Jump, pc.wrapping_add(sx((w & 0x7ff) as u64, 11) << 1)) }
        }
    }
    fn t32(&mut self, a: u16, b: u16, i: &mut Ins) {
        let (a, b) = (a as u32, b as u32);
        let pc = i.ip + 4;
        let (rn, rt, rd) = ((a & 15) as usize, (b >> 12 & 15) as usize, (b >> 8 & 15) as usize);
        if a & 0xf800 == 0xf000 && b & 0x8000 != 0 {
            let (s, j1, j2) = (a >> 10 & 1, b >> 13 & 1, b >> 11 & 1);
            let far = |low: u32| sx((s << 24 | (1 ^ j1 ^ s) << 23 | (1 ^ j2 ^ s) << 22 | (a & 0x3ff) << 12 | low << 1) as u64, 25);
            // The word is stored low half first, so the second half sits in the high bits.
            i.zap = 0x2fff_07ff;
            if b & 0xd000 == 0xd000 { i.go(Flow::Call, pc.wrapping_add(far(b & 0x7ff)) & 0xffff_ffff); return self.arm_call() }
            if b & 0xd001 == 0xc000 { i.go(Flow::Call, (pc & !3).wrapping_add(far(b & 0x7fe)) & 0xffff_ffff); return self.arm_call() }
            if b & 0xd000 == 0x9000 { return i.go(Flow::Jump, pc.wrapping_add(far(b & 0x7ff)) & 0xffff_ffff) }
            if b & 0xd000 == 0x8000 && a >> 7 & 7 != 7 { i.zap = 0; return i.go(Flow::Branch, pc.wrapping_add(sx((s << 20 | j2 << 19 | j1 << 18 | (a & 0x3f) << 12 | (b & 0x7ff) << 1) as u64, 21))) }
            if a == 0xf3de && b >> 8 == 0x8f { i.flow = Flow::Ret } else if a & 0xfff0 == 0xf7f0 && b & 0xf000 == 0xa000 { i.flow = Flow::Stop } else if a & 0xffe0 == 0xf3e0 { self.st.r[rd] = V::No }
            i.zap = 0;
            return;
        }
        let i12 = ((a >> 10 & 1) << 11 | (b >> 12 & 7) << 8 | b & 255) as u64;
        if a & 0xf800 == 0xf000 {
            match a & 0xfbf0 {
                0xf240 | 0xf2c0 => {
                    let k = ((a & 15) << 12) as u64 | i12;
                    let v = if a & 0x80 == 0 { V::Num(k) } else { match self.st.val(rd) { Some(o) => self.num(o & 0xffff | k << 16), None => V::No } };
                    if let V::Addr(t) = v { i.to(t, Kind::Addr); i.zap = 0x70ff_040f }
                    return if v == V::No { self.st.r[rd] = V::No } else { self.put(i, rd, v) };
                }
                0xf200 | 0xf2a0 if rn == 15 => { let t = if a & 0xa0 == 0 { (pc & !3) + i12 } else { (pc & !3).wrapping_sub(i12) }; i.to(t, Kind::Addr); return self.put(i, rd, V::Addr(t)) }
                0xf200 | 0xf2a0 => { let v = self.st.r[rn]; return self.sum(i, rd, v, if a & 0xa0 == 0 { i12 } else { i12.wrapping_neg() }) }
                0xf100 | 0xf110 if rd != 15 && rn != 13 => { let v = self.st.r[rn]; return match expand(i12 as u32) { Some(k) => self.sum(i, rd, v, k as u64), None => self.st.r[rd] = V::No } }
                0xf040 | 0xf050 if rn == 15 => { let v = expand(i12 as u32).map_or(V::No, |k| self.num(k as u64)); return if v == V::No { self.st.r[rd] = v } else { self.put(i, rd, v) } }
                _ => { if rd != 15 { self.st.r[rd] = V::No } return }
            }
        }
        if a & 0xfe00 == 0xf800 { // single loads and stores
            let (load, word) = (a >> 4 & 1 != 0, a >> 5 & 3 == 2 && a >> 8 & 1 == 0);
            if rn == 15 && load { let t = if a & 0x80 != 0 { (pc & !3) + (b & 0xfff) as u64 } else { (pc & !3).wrapping_sub((b & 0xfff) as u64) }; if word { return self.arm_lit(i, rt, t) } i.to(t, Kind::Addr); if rt != 15 { self.st.r[rt] = V::No } return }
            let at = if a & 0x80 != 0 { self.mem(i, rn, (b & 0xfff) as u64) } else if b & 0x0800 != 0 { let k = (b & 255) as u64; let k = if b & 0x200 != 0 { k } else { k.wrapping_neg() }; let r = self.mem(i, rn, if b & 0x400 != 0 { k } else { 0 }); if b & 0x100 != 0 && rn != 13 { self.st.r[rn] = V::No } r } else { None };
            if load && rt == 15 { if word { i.flow = if rn == 13 { Flow::Ret } else { Flow::IndJump } } return }
            if load { match at { Some(t) => self.load(i, rt, t, word), None => self.st.r[rt] = V::No } }
            return;
        }
        if a & 0xfe40 == 0xe800 { // several registers at once
            if rn != 13 && a & 0x20 != 0 { self.st.r[rn] = V::No }
            if a & 0x10 != 0 { for r in 0..13 { if b >> r & 1 != 0 { self.st.r[r] = V::No } } if b >> 15 != 0 { i.flow = Flow::Ret } }
            return;
        }
        if a & 0xfff0 == 0xe8d0 && b & 0xffe0 == 0xf000 { i.flow = Flow::IndJump; return }
        if a & 0xfe40 == 0xe840 { let k = ((b & 255) * 4) as u64; if rn == 15 { i.to((pc & !3).wrapping_add(if a & 0x80 != 0 { k } else { k.wrapping_neg() }), Kind::Addr) } else { self.mem(i, rn, if a & 0x80 != 0 { k } else { k.wrapping_neg() }); } if a & 0x10 != 0 || a & 0x0120 == 0 { self.st.r[rt] = V::No; self.st.r[rd] = V::No } return }
        if a & 0xef00 == 0xed00 { let k = ((b & 255) * 4) as u64; let k = if a & 0x80 != 0 { k } else { k.wrapping_neg() }; if rn == 15 { i.to((pc & !3).wrapping_add(k), Kind::Addr) } else { self.mem(i, rn, k); } return }
        if a & 0xec00 == 0xec00 { if a & 0x0f10 == 0x0e10 && rt != 15 { self.st.r[rt] = V::No } return }
        if rd != 15 { self.st.r[rd] = V::No }
        if a & 0xff80 == 0xfb80 && rt != 15 { self.st.r[rt] = V::No }
    }
    fn a32(&mut self, w: u32, i: &mut Ins) {
        let pc = i.ip + 8;
        let (c, rn, rd, rm) = (w >> 28, (w >> 16 & 15) as usize, (w >> 12 & 15) as usize, (w & 15) as usize);
        let maybe = c != 14;
        if c == 15 { if w >> 25 == 0x7d { i.zap = 0x01ff_ffff; i.go(Flow::Call, pc.wrapping_add(sx((w & 0xff_ffff) as u64, 24) << 2 | (w >> 23 & 2) as u64) & 0xffff_ffff); self.arm_call() } return }
        if w >> 25 & 7 == 5 { i.zap = 0x00ff_ffff; let t = pc.wrapping_add(sx((w & 0xff_ffff) as u64, 24) << 2) & 0xffff_ffff; if w >> 24 & 1 != 0 { i.go(Flow::Call, t); self.arm_call() } else { i.go(if maybe { Flow::Branch } else { Flow::Jump }, t) } return }
        if w & 0x0fff_ffd0 == 0x012f_ff10 { if w & 0x20 != 0 { self.indirect(i, rm, true); self.arm_call() } else if rm == 14 { i.flow = if maybe { Flow::Next } else { Flow::Ret } } else { self.indirect(i, rm, false) } return }
        if w & 0x0ff0_00f0 == 0x0120_0070 || w & 0x0ff0_00f0 == 0x07f0_00f0 { i.flow = Flow::Stop; return }
        let i12 = (w & 0xfff) as u64;
        let rot = || ((w & 255).rotate_right((w >> 8 & 15) * 2)) as u64;
        match w >> 25 & 7 {
            1 if w & 0x0ff0_0000 == 0x0300_0000 || w & 0x0ff0_0000 == 0x0340_0000 => {
                let k = (rn as u64) << 12 | i12;
                let v = if w & 0x0040_0000 == 0 { V::Num(k) } else { match self.st.val(rd) { Some(o) => self.num(o & 0xffff | k << 16), None => V::No } };
                if let V::Addr(t) = v { i.to(t, Kind::Addr); i.zap = 0x000f_0fff }
                if v == V::No || maybe { self.st.r[rd] = V::No } else { self.put(i, rd, v) }
            }
            1 => {
                let op = w >> 21 & 15;
                if matches!(op, 8..=11) { return }
                if rd == 15 { i.flow = Flow::IndJump; return }
                let k = rot();
                if maybe { self.st.r[rd] = V::No; return }
                match op { 4 | 2 if rn == 15 => { let t = if op == 4 { pc + k } else { pc.wrapping_sub(k) } & 0xffff_ffff; i.to(t, Kind::Addr); self.put(i, rd, V::Addr(t)) } 4 if rn != 13 => { let v = self.st.r[rn]; self.sum(i, rd, v, k) } 2 if rn != 13 => { let v = self.st.r[rn]; self.sum(i, rd, v, k.wrapping_neg()) } 13 => { let v = self.num(k); self.put(i, rd, v) } 15 => { let v = self.num(!k & 0xffff_ffff); self.put(i, rd, v) } _ => self.st.r[rd] = V::No }
            }
            0 => {
                if w & 0x90 == 0x90 { // multiplies and small loads
                    if w >> 5 & 3 == 0 { self.st.r[rn] = V::No; self.st.r[rd] = V::No } else { let k = (w >> 4 & 0xf0 | w & 15) as u64; if w >> 22 & 1 != 0 { self.mem(i, rn, if w >> 23 & 1 != 0 { k } else { k.wrapping_neg() }); } if w >> 24 & 1 == 0 || w >> 21 & 1 != 0 { self.st.r[rn] = V::No } if w >> 20 & 1 != 0 || w >> 5 & 3 == 2 { self.st.r[rd] = V::No; if rd < 15 { self.st.r[rd + 1] = V::No } } }
                    return;
                }
                let op = w >> 21 & 15;
                if matches!(op, 8..=11) { if w >> 20 & 1 == 0 { self.st.r[rd] = V::No } return }
                let plain = w & 0xff0 == 0;
                if rd == 15 { if op == 13 && rm == 14 { i.flow = Flow::Ret } else if op == 13 && plain { self.indirect(i, rm, false) } else { i.flow = Flow::IndJump } return }
                if maybe { self.st.r[rd] = V::No; return }
                if op == 4 && plain && (rn == 15 || rm == 15) { let v = self.st.r[if rn == 15 { rm } else { rn }]; return self.plus_pc(i, rd, v, pc) }
                if op == 13 && plain { let v = self.st.r[rm]; self.st.r[rd] = v; return }
                self.st.r[rd] = V::No;
            }
            2 | 3 => {
                if w >> 25 & 1 != 0 && w >> 4 & 1 != 0 { if rn != 15 { self.st.r[rn] = V::No } self.st.r[rd] = V::No; return } // media
                let (load, byte, up, pre) = (w >> 20 & 1 != 0, w >> 22 & 1 != 0, w >> 23 & 1 != 0, w >> 24 & 1 != 0);
                let at = if w >> 25 & 1 != 0 { // [rn, rm]
                    if w & 0xff0 == 0 && up && pre { match (if rn == 15 { V::Addr(pc) } else { self.st.r[rn] }, self.st.r[rm]) { (V::Addr(a), V::Num(k)) | (V::Num(k), V::Addr(a)) => { let t = a.wrapping_add(k) & 0xffff_ffff; i.to(t, Kind::Addr); Some(t) } _ => None } } else { None }
                } else {
                    let k = if up { i12 } else { i12.wrapping_neg() };
                    if rn == 15 { let t = pc.wrapping_add(k); if load && !byte && !maybe { return self.arm_lit(i, rd, t) } i.to(t, Kind::Addr); Some(t) } else { self.mem(i, rn, if pre { k } else { 0 }) }
                };
                if (!pre || w >> 21 & 1 != 0) && rn != 13 && rn != 15 { self.st.r[rn] = V::No }
                if load { if rd == 15 { i.flow = if rn == 13 { Flow::Ret } else { if let Some(t) = at { i.n = 0; i.to(t, Kind::Jump) } Flow::IndJump } } else { match at { Some(t) if !maybe => self.load(i, rd, t, !byte), _ => self.st.r[rd] = V::No } } }
            }
            4 => { if w >> 21 & 1 != 0 && rn != 13 { self.st.r[rn] = V::No } if w >> 20 & 1 != 0 { for r in 0..13 { if w >> r & 1 != 0 { self.st.r[r] = V::No } } if w >> 15 & 1 != 0 && !maybe { i.flow = Flow::Ret } } }
            6 => { if w >> 24 & 1 != 0 { let k = ((w & 255) * 4) as u64; let k = if w >> 23 & 1 != 0 { k } else { k.wrapping_neg() }; if rn == 15 { i.to(pc.wrapping_add(k), Kind::Addr) } else { self.mem(i, rn, k); } } else if w & 0x0fe0_0000 == 0x0c40_0000 && w >> 20 & 1 != 0 { self.st.r[rd] = V::No; self.st.r[rn] = V::No } }
            7 => if w >> 24 & 1 != 0 { self.arm_call() } else if w >> 20 & 1 != 0 && w >> 4 & 1 != 0 && rd != 15 { self.st.r[rd] = V::No },
            _ => {}
        }
    }

    /// Follow registers through the common language. Slower than the hand-written forms above, and simpler.
    fn lifted(&mut self, w: u32, i: &mut Ins) {
        use crate::ir::{self, E, S, To};
        let mut code = vec![];
        crate::ppc::lift(w, i.ip, self.arch.ptr() as u8, self.e.be, &mut code);
        const X: u32 = 0x8000_0000; // registers past the first 32 live among the stack slots
        fn get(c: &Cur, r: u32) -> V { if r < 32 { c.st.r[r as usize] } else { c.st.stack.iter().find(|x| x.0 == X | r as u32).map_or(V::No, |x| x.1) } }
        fn val(c: &mut Cur, e: &E, i: &mut Ins) -> V {
            let m = if c.arch.ptr() == 4 { 0xffff_ffff } else { u64::MAX };
            match e {
                E::K(v) if *v & 0xffff == 0 && *v != 0 && !c.e.pie => V::Page(*v), E::K(v) => c.num(*v), E::R(r) => get(c, *r),
                E::Bi(o @ (ir::B::Add | ir::B::Or), _, a, b) => { let (x, y) = (val(c, a, i), val(c, b, i)); match (x, y) { (V::Page(p) | V::Addr(p), V::Num(k)) | (V::Num(k), V::Page(p) | V::Addr(p)) if *o == ir::B::Add => { let t = p.wrapping_add(k) & m; if k & 0xffff == 0 && k != 0 { V::Page(t) } else { V::Addr(t) } } (V::Page(p) | V::Addr(p), V::Page(k)) => V::Page(p.wrapping_add(k) & m), (V::Page(p), V::Num(k)) if *o == ir::B::Or => V::Addr(p | k), (V::Num(p), V::Num(k)) => c.num(if *o == ir::B::Or { p | k } else { p.wrapping_add(k) & m }), _ => V::No } }
                E::Un(_, _, a) => { val(c, a, i); V::No } E::Ld(a, n) => { let at = val(c, a, i); if let V::Addr(a) | V::Page(a) = at { i.to(a, Kind::Addr); if *n as usize == c.arch.ptr() { return match c.ptr(a).filter(|_| c.fixed_slot(a)) { Some(p) => { i.to(p, Kind::Addr); V::Addr(p) } None => V::Slot(a) } } } V::No }
                E::Bi(_, _, a, b) => { val(c, a, i); val(c, b, i); V::No } _ => V::No,
            }
        }
        for s in &code {
            match s {
                S::Set(r, e) => {
                    let v = val(self, e, i);
                    // The link register holds a true address even where addresses are not fixed.
                    let v = if *r == crate::ppc::LR && let E::K(a) = e { V::Addr(*a) } else { v };
                    if *r < 32 { if let V::Addr(t) = v && !matches!(e, E::R(_)) && self.e.mapped(t) && !matches!(e, E::Ld(..)) { i.to(t, Kind::Addr); i.zap = 0xffff } if v == V::No || matches!(v, V::Page(_) | V::Slot(_)) { self.st.r[*r as usize] = v } else { self.put(i, *r as usize, v) } }
                    else { self.st.stack.retain(|x| x.0 != X | *r as u32); if v != V::No { self.st.stack.push((X | *r as u32, v)) } }
                }
                S::St(a, v, _) => { val(self, v, i); if let V::Addr(t) | V::Page(t) = val(self, a, i) { i.to(t, Kind::Addr); i.zap = 0xffff } }
                S::Fl(..) | S::Vec(_) => {}
                S::Br(_, t) => { i.zap = 0xfffc; i.go(Flow::Branch, *t) }
                S::Jmp(To::At(t)) => { i.zap = 0x03ff_fffc; let t = self.global(*t); i.go(Flow::Jump, t) }
                S::Call(To::At(t)) => { i.zap = 0x03ff_fffc; let t = self.global(*t); i.go(Flow::Call, t); self.after_ppc() }
                S::Jmp(To::Reg(e)) | S::Call(To::Reg(e)) => { let call = matches!(s, S::Call(_)); i.flow = if call { Flow::IndCall } else { Flow::IndJump }; let k = if call { Kind::Call } else { Kind::Jump }; if let V::Addr(t) | V::Slot(t) | V::Page(t) = val(self, e, i) { i.to(t, k) } if call { self.after_ppc() } }
                S::Ret => i.flow = Flow::Ret,
                S::If(_, v) => if let [x] = &v[..] { match x { S::Call(To::At(t)) => { i.go(Flow::Call, *t); self.after_ppc() } S::Call(_) => { i.flow = Flow::IndCall; self.after_ppc() } S::No(_) => {} _ => i.flow = Flow::Next } },
                S::No(t) => { i.flow = if t == "trap" || w == 0 { Flow::Stop } else { Flow::Next }; let d = (w >> 21 & 31) as usize; if t != "trap" && w >> 26 == 31 { self.st.r[d] = V::No } }
            }
        }
    }
    /// Calls within one 64-bit PowerPC file skip the two instructions that set up the data register.
    fn global(&self, t: u64) -> u64 {
        if self.arch != Arch::Ppc64 || t < 8 { return t }
        let w = |a: u64| self.e.slice(a, a + 4).filter(|b| b.len() == 4).map_or(0, |b| { let w: [u8; 4] = b.try_into().unwrap(); if self.e.be { u32::from_be_bytes(w) } else { u32::from_le_bytes(w) } });
        if matches!(w(t - 8) >> 16, 0x3c4c | 0x3c40) && w(t - 4) >> 16 == 0x3842 { t - 8 } else { t }
    }
    fn after_ppc(&mut self) { self.clobber(0, 0); self.clobber(3, 12); self.st.stack.retain(|x| x.0 & 0x8000_0000 == 0) }
    fn mips(&mut self, w: u32, i: &mut Ins) {
        let (rs, rt, rd) = ((w >> 21 & 31) as usize, (w >> 16 & 31) as usize, (w >> 11 & 31) as usize);
        let k = sx((w & 0xffff) as u64, 16);
        let near = i.ip.wrapping_add(4).wrapping_add(k << 2) & 0xffff_ffff;
        let half = |c: &Self| rs == 28 || matches!(c.st.r[rs], V::Page(_));
        match w >> 26 {
            0 => match w & 63 {
                8 => if rs == 31 { i.flow = Flow::Ret } else { self.indirect(i, rs, false) },
                9 => { self.indirect(i, rs, true); self.mips_call() }
                0x21 | 0x25 if rt == 0 => { let v = self.st.r[rs]; self.st.r[rd] = v }
                0x21 => { self.add_mips(i, rd, rs, rt) }
                0x0d => i.flow = Flow::Stop,
                0x0c => { self.st.r[2] = V::No; self.st.r[7] = V::No }
                0x11 | 0x13 | 0x18..=0x1b | 0x0f | 0x34 => {}
                _ => self.st.r[rd] = V::No,
            },
            1 => if rt == 0x11 { i.zap = 0xffff; i.go(Flow::Call, near); self.mips_call() } else { i.go(Flow::Branch, near) },
            2 | 3 => { i.zap = 0x03ff_ffff; let t = (i.ip + 4) & 0xf000_0000 | ((w & 0x03ff_ffff) as u64) << 2; if w >> 26 == 3 { i.go(Flow::Call, t); self.mips_call() } else { i.go(Flow::Jump, t) } }
            4 if rs == 0 && rt == 0 => i.go(Flow::Jump, near),
            4..=7 | 0x14..=0x17 => i.go(Flow::Branch, near),
            0x0f => { let v = ((w & 0xffff) as u64) << 16; i.zap = 0xffff; self.st.r[rt] = if self.pinned == V::No && rt == 28 || (!self.e.pie && self.e.segs.iter().any(|s| v + 0x8000 >= s.va && v < s.va + s.mem + 0x8000)) { V::Page(v) } else { V::Num(v) } }
            8 | 9 => { if half(self) { i.zap = 0xffff } if rs == 29 { self.st.r[rt] = V::No; return } if rs == 0 { let v = V::Num(k & 0xffff_ffff); return self.put(i, rt, v) } let a = self.st.r[rs]; if rt == 28 { self.st.r[28] = match a { V::Page(p) | V::Num(p) => V::Page(p.wrapping_add(k) & 0xffff_ffff), x => x }; return } self.sum(i, rt, a, k) }
            0x0d => { let v = match self.st.val(rs) { Some(v) => self.num(v | (w & 0xffff) as u64), None => V::No }; if let V::Addr(t) = v { i.to(t, Kind::Addr); i.zap = 0xffff } if v == V::No { self.st.r[rt] = v } else { self.put(i, rt, v) } }
            0x0a..=0x0e => self.st.r[rt] = V::No,
            0x1c | 0x1f => self.st.r[if w >> 26 == 0x1f && !matches!(w & 63, 0x20 | 0x3b) { rt } else if w >> 26 == 0x1f && w & 63 == 0x3b { rt } else { rd }] = V::No,
            0x11 => if rs == 8 { i.go(Flow::Branch, near) } else if matches!(rs, 0 | 2 | 3) { self.st.r[rt] = V::No },
            0x23 if matches!(rs, 29 | 30) => { let v = self.st.stack.iter().find(|x| x.0 == w & 0xffff).map_or(V::No, |x| x.1); if rt != 28 || v != V::No { self.st.r[rt] = v } }
            0x2b if matches!(rs, 29 | 30) => { let k = w & 0xffff; self.st.stack.retain(|x| x.0 != k); if matches!(self.st.r[rt], V::Addr(_) | V::Page(_) | V::Slot(_)) && self.st.stack.len() < 64 { let v = self.st.r[rt]; self.st.stack.push((k, v)) } }
            0x20..=0x26 | 0x30 | 0x31 | 0x35 => { if half(self) { i.zap = 0xffff } let a = self.mem(i, rs, k); if matches!(w >> 26, 0x31 | 0x35) { return } match a { Some(a) => { self.load(i, rt, a, w >> 26 == 0x23); // a table entry may hold just the upper part of an address
                    if let V::Addr(p) = self.st.r[rt] && p & 0xffff == 0 { self.st.r[rt] = V::Page(p) } } None => if rt != 28 { self.st.r[rt] = V::No } } }
            0x28..=0x2b | 0x2e | 0x39 | 0x3d => { if half(self) { i.zap = 0xffff } self.mem(i, rs, k); }
            0x38 => self.st.r[rt] = V::No,
            _ => {}
        }
    }
    fn add_mips(&mut self, i: &mut Ins, d: usize, a: usize, b: usize) {
        if d == 28 && let (Some(x), Some(y)) = (self.st.val(a), self.st.val(b)) { self.pinned = V::Addr(x.wrapping_add(y) & 0xffff_ffff); self.st.r[28] = self.pinned; return }
        self.add2(i, d, a, b)
    }
    fn mips_call(&mut self) { self.clobber(1, 15); self.st.r[24] = V::No; self.st.r[25] = V::No; self.st.r[31] = V::No }

    fn x86(&mut self, ip: u64) -> Option<Ins> {
        let bits = if self.arch == Arch::X64 { 64 } else { 32 };
        let b = self.e.slice(ip, ip + 15)?;
        let d = Decoder::with_ip(bits, b, ip, DecoderOptions::NONE);
        let mut d = d;
        if !d.can_decode() { return None }
        let x = d.decode();
        if x.is_invalid() { return None }
        Some(self.view(&d, &x))
    }
    /// The common view of a decoded x86 instruction.
    pub fn view(&mut self, d: &Decoder, x: &Instruction) -> Ins {
        let mut i = Ins::new(x.ip());
        i.len = x.len() as u32;
        i.flow = match x.flow_control() { FlowControl::Next => Flow::Next, FlowControl::ConditionalBranch | FlowControl::XbeginXabortXend => Flow::Branch, FlowControl::UnconditionalBranch => Flow::Jump, FlowControl::Call => Flow::Call, FlowControl::IndirectBranch => Flow::IndJump, FlowControl::IndirectCall => Flow::IndCall, FlowControl::Return => Flow::Ret, FlowControl::Interrupt if x.mnemonic() == Mnemonic::Syscall || x.mnemonic() == Mnemonic::Int => Flow::Next, _ => Flow::Stop };
        let (e, small) = (self.e, self.arch == Arch::X86);
        if small && e.got != 0 { match self.at.remove(&i.ip) { Some(s) => if self.dead { self.st = s } else { self.st.meet(&s) }, None if self.dead => self.st.got = self.home, _ => {} } self.dead = false }
        let mut zn = 0;
        let mut zap = |i: &mut Ins, o: usize, n: usize| if n > 0 && zn < 2 { i.zx[zn] = (o as u8, n as u8); zn += 1 };
        for k in 0..x.op_count() {
            match x.op_kind(k) {
                OpKind::NearBranch64 | OpKind::NearBranch32 | OpKind::NearBranch16 => { let t = x.near_branch_target(); i.to(t, match i.flow { Flow::Call => Kind::Call, Flow::Branch => Kind::Branch, _ => Kind::Jump }); let c = d.get_constant_offsets(x); if c.immediate_size() == 4 { zap(&mut i, c.immediate_offset(), 4) } }
                OpKind::Memory => {
                    let kind = match i.flow { Flow::IndCall => Kind::Call, Flow::IndJump => Kind::Jump, _ => Kind::Addr };
                    let base = x.memory_base();
                    let (big, disp) = (x.memory_displ_size() >= 4, x.memory_displacement64());
                    if matches!(base, Register::RIP | Register::EIP) { i.to(disp, kind); zap(&mut i, d.get_constant_offsets(x).displacement_offset(), 4) }
                    else if small && e.got != 0 && base != Register::None && self.st.got >> base.number() & 1 != 0 && (big || e.mapped(disp.wrapping_add(e.got) & 0xffff_ffff)) { let t = disp.wrapping_add(e.got) & 0xffff_ffff; i.to(t, kind); let c = d.get_constant_offsets(x); zap(&mut i, c.displacement_offset(), c.displacement_size()) }
                    else if big && !e.pie { i.to(disp, kind); if e.off(disp).is_some() || e.mapped(disp) { zap(&mut i, d.get_constant_offsets(x).displacement_offset(), 4) } }
                }
                OpKind::Immediate32 | OpKind::Immediate32to64 | OpKind::Immediate64 if !e.pie => { let v = x.immediate(k); i.to(v, Kind::Addr); if e.mapped(v) { let c = d.get_constant_offsets(x); zap(&mut i, c.immediate_offset(), c.immediate_size()) } }
                _ => {}
            }
        }
        // A jump to a full segment address, as start-up code has, leads outside what can be followed.
        if matches!(i.flow, Flow::Jump | Flow::Branch | Flow::Call) && !(0..x.op_count()).any(|k| matches!(x.op_kind(k), OpKind::NearBranch64 | OpKind::NearBranch32 | OpKind::NearBranch16)) { i.flow = if i.flow == Flow::Call { Flow::IndCall } else { Flow::IndJump } }
        if x.op_count() >= 2 && x.op0_kind() == OpKind::Register && x.op0_register().is_gpr() {
            let r = x.op0_register().full_register().number() as u8;
            match (x.mnemonic(), x.op1_kind()) {
                (Mnemonic::Lea, _) if i.n > 0 => i.set = Some(Set { reg: r, val: i.refs[0].0, addr: true }),
                (Mnemonic::Mov, OpKind::Immediate32 | OpKind::Immediate32to64 | OpKind::Immediate64) => { let v = x.immediate(1); i.set = Some(Set { reg: r, val: v, addr: !e.pie && e.mapped(v) }) }
                (Mnemonic::Mov, OpKind::Memory) if small && matches!(x.memory_base(), Register::EBP | Register::ESP) && x.memory_index() == Register::None => { let k = (x.memory_displacement64() as u32) << 1 | (x.memory_base() == Register::ESP) as u32; let g = self.st.stack.iter().any(|s| s.0 == k); self.st.got = self.st.got & !(1 << r) | (g as u32) << r }
                (Mnemonic::Mov, OpKind::Register) if small => { let s = x.op1_register(); if s.is_gpr32() { self.st.got = self.st.got & !(1 << r) | (self.st.got >> s.number() & 1) << r } }
                (Mnemonic::Add, OpKind::Immediate32 | OpKind::Immediate8to32) if small && e.got != 0 => { let from = (e.got as u32).wrapping_sub(x.immediate(1) as u32) as u64; if from <= x.ip() && x.ip() - from <= 32 { self.st.got |= 1 << r; self.home = self.st.got; let c = d.get_constant_offsets(x); zap(&mut i, c.immediate_offset(), c.immediate_size()) } else { self.st.got &= !(1 << r) } }
                (Mnemonic::Cmp | Mnemonic::Test, _) => {}
                _ if small => self.st.got &= !(1 << r),
                _ => {}
            }
        }
        // A library keeps the address of its data in a register, and parks it on the stack when it runs short.
        if small && e.got != 0 && x.mnemonic() == Mnemonic::Mov && x.op0_kind() == OpKind::Memory && matches!(x.memory_base(), Register::EBP | Register::ESP) && x.memory_index() == Register::None && x.op1_kind() == OpKind::Register && x.op1_register().is_gpr32() {
            let k = (x.memory_displacement64() as u32) << 1 | (x.memory_base() == Register::ESP) as u32;
            self.st.stack.retain(|s| s.0 != k);
            if self.st.got >> x.op1_register().number() & 1 != 0 { self.st.stack.push((k, V::No)) }
        }
        if small && e.got != 0 {
            if x.mnemonic() == Mnemonic::Pop && x.op0_kind() == OpKind::Register { self.st.got &= !(1 << x.op0_register().full_register().number()) }
            if matches!(i.flow, Flow::Call | Flow::IndCall) { self.st.got &= !7 }
            if matches!(i.flow, Flow::Branch | Flow::Jump) && i.refs[0].0 > i.ip { let s = self.st.clone(); self.at.entry(i.refs[0].0).and_modify(|o| o.meet(&s)).or_insert(s); }
            self.dead = matches!(i.flow, Flow::Jump | Flow::IndJump | Flow::Ret | Flow::Stop);
        }
        i
    }
}
/// Thumb's packed constants.
fn expand(k: u32) -> Option<u32> { let b = k & 255; Some(match k >> 8 { 0 => b, 1 => b | b << 16, 2 => b << 8 | b << 24, 3 => b * 0x0101_0101, _ => (b | 0x80).rotate_right(k >> 7 & 31) }) }

/// RISC-V code measures small data from one register that never changes.
pub fn global_pointer(e: &Elf) -> Option<u64> { if matches!(e.arch, Arch::Riscv64 | Arch::Riscv32) { gp(e) } else { None } }
fn gp(e: &Elf) -> Option<u64> {
    static CACHE: std::sync::Mutex<Vec<(usize, Option<u64>)>> = std::sync::Mutex::new(vec![]);
    let key = e.data.as_ptr() as usize ^ e.data.len();
    if let Some(x) = CACHE.lock().unwrap().iter().find(|x| x.0 == key) { return x.1 }
    let mut g = None;
    e.symbols(|n, v, d| if d && n == b"__global_pointer$" { g = Some(v) });
    // Otherwise the program's first instructions set it.
    if g.is_none() && e.entry != 0 && !e.pie { for k in 0..16 { let ip = e.entry + k * 2; if let Some(b) = e.slice(ip, ip + 8) && b.len() == 8 { let (a, c) = (u32::from_le_bytes(b[..4].try_into().unwrap()), u32::from_le_bytes(b[4..].try_into().unwrap())); if a & 0xfff == 0x197 && c & 0xfffff == 0x18193 { g = Some(ip.wrapping_add(sx((a & 0xffff_f000) as u64, 32)).wrapping_add(sx((c >> 20) as u64, 12))); break } } } }
    let mut c = CACHE.lock().unwrap();
    if c.len() > 64 { c.clear() }
    c.push((key, g));
    g
}

/// Hand every instruction of a function to `f`.
pub fn each(e: &Elf, f: Func, mut cb: impl FnMut(&Ins)) {
    let mut c = Cur::new(e, f);
    if e.arch.x86() {
        let Some(b) = e.slice(f.start, f.end) else { return };
        let mut d = Decoder::with_ip(if e.arch == Arch::X64 { 64 } else { 32 }, b, f.start, DecoderOptions::NONE);
        let mut x = Instruction::default();
        while d.can_decode() { d.decode_out(&mut x); if x.is_invalid() { continue } cb(&c.view(&d, &x)) }
        return;
    }
    let mut ip = f.start;
    let step = if matches!(e.arch, Arch::Arm64 | Arch::Mips | Arch::Ppc | Arch::Ppc64) || (e.arch == Arch::Arm && !f.thumb) { 4 } else { 2 };
    while ip < f.end { match c.step(ip) { Some(i) => { cb(&i); ip = i.next() } None => ip += step } }
}
/// Which argument a register carries when a function is called.
pub fn arg(e: &Elf, reg: u8) -> Option<usize> {
    let order: &[u8] = match (e.arch, e.format) { (Arch::X64, "PE") => &[1, 2, 8, 9], (Arch::X64, _) => &[7, 6, 2, 1, 8, 9], (Arch::X86, _) => &[], (Arch::Arm64, _) => &[0, 1, 2, 3, 4, 5, 6, 7], (Arch::Arm, _) => &[0, 1, 2, 3], (Arch::Mips, _) => &[4, 5, 6, 7], (Arch::Ppc | Arch::Ppc64, _) => &[3, 4, 5, 6, 7, 8, 9, 10], _ => &[10, 11, 12, 13, 14, 15, 16, 17] };
    order.iter().position(|r| *r == reg)
}

/// Find the import stubs in one area: code that jumps through a pointer the loader fills.
pub fn stubs(e: &Elf, a: u64, b: u64, size: u64, at: &HashMap<u64, u32>, out: &mut Vec<(u64, u32)>) {
    let f = Func { start: a, end: b, thumb: false };
    if e.arch == Arch::X86 {
        // These stubs count on the caller having the address of the data in EBX.
        let mut c = Cur::new(e, f);
        c.st.got = 1 << 3;
        c.home = 1 << 3;
        let mut ip = a;
        while ip < b { let Some(i) = c.step(ip) else { ip += 1; continue }; for (t, _) in i.refs() { if let Some(&k) = at.get(t) { out.push((a + (ip - a) / size.max(1) * size.max(1), k)) } } ip = i.next() }
        return;
    }
    each(e, f, |i| for (t, _) in i.refs() { if let Some(&k) = at.get(t) {
        if size > 0 { out.push((a + (i.ip - a) / size * size, k)) }
        else if i.flow == Flow::IndJump && i.ip >= a + 8 { out.push((i.ip - 8, k)); if e.slice(i.ip - 12, i.ip - 10) == Some(&[0x78, 0x47]) { out.push((i.ip - 12, k)) } }
    } });
}
/// PowerPC import stubs sit among the code: they load a pointer and jump to it through CTR.
/// Position-independent 32-bit ones measure from a register their caller set up.
pub fn ppc_stubs(e: &Elf, at: &HashMap<u64, u32>, out: &mut Vec<(u64, u32)>) {
    let word = |a: u64| e.slice(a, a + 4).filter(|b| b.len() == 4).map_or(0, |b| { let w: [u8; 4] = b.try_into().unwrap(); if e.be { u32::from_be_bytes(w) } else { u32::from_le_bytes(w) } });
    let mut pic: HashMap<u64, (u64, u32)> = HashMap::default();
    for s in e.segs.iter().filter(|s| s.exec) {
        let mut a = s.va + 8;
        while a + 8 <= s.va + s.len as u64 {
            let m = word(a);
            if !matches!(m, 0x7d69_03a6 | 0x7d89_03a6) || word(a + 4) != 0x4e80_0420 { a += 4; continue }
            let load = word(a - 4);
            let mut from = a - 4;
            let hi = word(a - 8);
            if hi >> 26 == 15 { from = a - 8 }
            if word(from - 4) >> 16 == 0xf841 { from -= 4 }
            let low = (load & 0xffff) as i16 as i64;
            let up = if hi >> 26 == 15 { ((hi & 0xffff) as i16 as i64) << 16 } else { 0 };
            let base = if hi >> 26 == 15 { hi >> 16 & 31 } else { load >> 16 & 31 };
            let off = up + if load >> 26 == 58 { low & !3 } else { low };
            if load >> 26 == 32 || load >> 26 == 58 {
                match base { 0 => if let Some(&k) = at.get(&(off as u64 & 0xffff_ffff)) { out.push((from, k)) }, 2 if e.arch == Arch::Ppc64 => if let Some(g) = e.secs.iter().find(|s| s.name == ".got") && let Some(&k) = at.get(&(g.va + 0x8000).wrapping_add(off as u64)) { out.push((from, k)) }, b => { pic.insert(from, (off as u64, b)); } }
            }
            a += 8;
        }
    }
    if pic.is_empty() { return }
    // Find one caller of each and see what its register holds there.
    let mut from: HashMap<u64, Vec<u64>> = HashMap::default();
    for s in e.segs.iter().filter(|s| s.exec) { for k in 0..s.len as u64 / 4 { let a = s.va + k * 4; let w = word(a); if w >> 26 == 18 && w & 3 == 1 { let t = a.wrapping_add(sx((w & 0x3ff_fffc) as u64, 26)) & 0xffff_ffff; if pic.contains_key(&t) { from.entry(t).or_default().push(a) } } } }
    let mut held: HashMap<u64, HashMap<u64, [V; 2]>> = HashMap::default();
    for (stub, (off, reg)) in &pic {
        for site in from.get(stub).into_iter().flatten().take(3) {
            let Some(f) = e.func_at(*site) else { continue };
            let regs = held.entry(f.start).or_insert_with(|| { let mut m = HashMap::default(); let mut c = Cur::new(e, f); let mut ip = f.start; while ip < f.end { m.insert(ip, [c.st.r[30], c.st.r[29]]); match c.step(ip) { Some(i) => ip = i.next(), None => ip += 4 } } m });
            if let Some(V::Addr(g) | V::Page(g)) = regs.get(site).map(|r| r[(*reg != 30) as usize]) && let Some(&k) = at.get(&(g.wrapping_add(*off) & 0xffff_ffff)) { out.push((*stub, k)); break }
        }
    }
}
/// Windows programs may reach an import through a one-jump function placed anywhere in the code.
pub fn pe_thunks(e: &Elf, at: &HashMap<u64, u32>, out: &mut Vec<(u64, u32)>) {
    for s in e.segs.iter().filter(|s| s.exec) {
        let b = &e.data[s.off..s.off + s.len];
        if e.arch.x86() {
            for p in memchr::memmem::find_iter(b, b"\xff\x25") {
                let Some(x) = b.get(p + 2..p + 6) else { break };
                let v = u32::from_le_bytes(x.try_into().unwrap());
                let ip = s.va + p as u64;
                let t = if e.arch == Arch::X64 { (ip + 6).wrapping_add(v as i32 as i64 as u64) } else { v as u64 };
                if let Some(&k) = at.get(&t) { out.push((ip, k)) }
            }
        } else if e.arch == Arch::Arm64 {
            for (p, w) in b.chunks_exact(4).enumerate().skip(2) {
                if u32::from_le_bytes(w.try_into().unwrap()) & 0xffff_fc1f != 0xd61f_0000 { continue }
                let ip = s.va + p as u64 * 4;
                each(e, Func { start: ip - 8, end: ip + 4, thumb: false }, |i| if i.ip == ip - 4 { for (t, _) in i.refs() { if let Some(&k) = at.get(t) { out.push((ip - 8, k)) } } });
            }
        }
    }
}

/// ARM or Thumb? Only used where the file does not say.
pub fn looks_thumb(e: &Elf, a: u64) -> bool {
    if a & 2 != 0 { return true }
    let Some(b) = e.slice(a, a + 32) else { return true };
    if b.len() < 4 || b[1] == 0xb5 || (b[0] == 0x2d && b[1] == 0xe9) { return true }
    // Most ARM instructions always run, which shows in the top four bits. Thumb has something else there four times in five.
    let first = b[..b.len().min(16)].chunks_exact(4).all(|w| w[3] >> 4 == 0xe || w[3] & 0xf0 < 0xe0 && w[3] & 0x0e == 0x0a);
    let (n, k) = b.chunks_exact(4).fold((0, 0), |(n, k), w| (n + (w[3] >> 4 == 0xe) as usize, k + 1));
    !(first || b[3] >> 4 == 0xe && k >= 4 && n * 8 >= k * 5)
}
/// Does the code at `a` read like real instructions for a while?
fn plausible(e: &Elf, a: u64, thumb: bool) -> bool {
    let mut c = Cur::new(e, Func { start: a, end: u64::MAX, thumb });
    let mut ip = a;
    let mut same = 0;
    let first = e.slice(a, a + 2);
    for k in 0..24 {
        let Some(i) = c.step(ip) else { return false };
        if e.slice(ip, ip + 2) == first { same += 1 }
        if i.flow == Flow::Stop { return false }
        if matches!(i.flow, Flow::Jump | Flow::Call | Flow::Branch) && i.refs().first().is_none_or(|r| !e.is_code(r.0)) { return false }
        if matches!(i.flow, Flow::Ret | Flow::Jump | Flow::IndJump) { return k > 0 || i.flow != Flow::IndJump }
        ip = i.next();
    }
    same < 12
}
fn prologue(e: &Elf, b: &[u8], a: u64) -> Option<bool> {
    let w = |k: usize| b.get(k..k + 4).map_or(0, |x| u32::from_le_bytes(x.try_into().unwrap()));
    match e.arch {
        Arch::X64 => [&[0xf3u8, 0x0f, 0x1e, 0xfa][..], &[0x55, 0x48, 0x89, 0xe5], &[0x55, 0x48, 0x8b, 0xec], &[0x48, 0x83, 0xec], &[0x48, 0x81, 0xec], &[0x48, 0x89, 0x5c, 0x24], &[0x41, 0x57], &[0x41, 0x56], &[0x41, 0x55], &[0x41, 0x54], &[0x55, 0x53], &[0x40, 0x53], &[0x40, 0x55]].iter().any(|p| b.starts_with(p)).then_some(false),
        Arch::X86 => [&[0x55u8, 0x89, 0xe5][..], &[0x55, 0x8b, 0xec], &[0x8b, 0xff, 0x55], &[0xf3, 0x0f, 0x1e, 0xfb], &[0x83, 0xec], &[0x57, 0x56, 0x53], &[0x55, 0x57, 0x56]].iter().any(|p| b.starts_with(p)).then_some(false),
        Arch::Arm64 => (w(0) & 0xffc0_7fff == 0xa980_7bfd || w(0) == 0xd503_233f || w(0) & 0xffc0_03ff == 0xd100_03ff).then_some(false),
        Arch::Arm => if b.get(1) == Some(&0xb5) || (b.first() == Some(&0x2d) && b.get(1) == Some(&0xe9)) { Some(true) } else if a & 3 == 0 && w(0) >> 16 == 0xe92d { Some(false) } else { None },
        Arch::Mips => { let w = b.get(..4).map_or(0, |x| if e.be { u32::from_be_bytes(x.try_into().unwrap()) } else { u32::from_le_bytes(x.try_into().unwrap()) }); (w >> 16 == 0x27bd && w & 0x8000 != 0 || w >> 16 == 0x3c1c).then_some(false) }
        Arch::Ppc | Arch::Ppc64 => { let w = b.get(..4).map_or(0, |x| if e.be { u32::from_be_bytes(x.try_into().unwrap()) } else { u32::from_le_bytes(x.try_into().unwrap()) }); (w >> 16 == 0x9421 && w & 0x8000 != 0 || w == 0x7c08_02a6 || w >> 16 == 0x3c4c || w >> 16 == 0xf821 && w & 0x8001 == 0x8001).then_some(false) }
        _ => { let h = w(0); (h & 0xffff == 0x1101 || h & 0xef83 == 0x6101 && h & 0x1000 != 0 || h & 0xfffff == 0x10113 && h >> 31 != 0).then_some(false) }
    }
}

/// Work out the functions of a program that records none: follow every call and branch from the
/// places known to be code, then look at pointers and at how functions usually begin.
/// An odd start means Thumb.
pub fn discover(e: &Elf, seeds: &[u64]) -> Vec<Func> {
    let arm = e.arch == Arch::Arm;
    let split = |a: u64| if arm { (a & !1, a & 1 != 0) } else { (a, false) };
    let areas: Vec<_> = e.segs.iter().filter(|s| s.exec).copied().collect();
    let mut seen: Vec<Vec<u8>> = areas.iter().map(|s| vec![0u8; s.len]).collect();
    let find = |a: u64| areas.iter().position(|s| a >= s.va && a - s.va < s.len as u64).map(|k| (k, (a - areas[k].va) as usize));
    let mut starts: BTreeMap<u64, (bool, u64, bool)> = BTreeMap::new(); // thumb, end, has a computed jump
    let mut work: Vec<u64> = seeds.to_vec();
    // Where the file itself says that a function begins, none before it runs on.
    let known: std::collections::BTreeSet<u64> = seeds.iter().map(|s| split(*s).0).collect();
    if e.entry != 0 { work.push(e.entry) }
    for s in e.secs.iter().filter(|s| matches!(s.name.as_str(), ".init" | ".fini")) { work.push(s.va) }
    let align: u64 = match e.arch { Arch::Arm64 | Arch::Mips | Arch::Ppc | Arch::Ppc64 => 4, Arch::X64 | Arch::X86 => 1, _ => 2 };
    let mut round = 0;
    loop {
        while let Some(a) = work.pop() {
            let (a, thumb) = split(a);
            if a % align != 0 || starts.contains_key(&a) || starts.len() > 2_000_000 { continue }
            let Some((k0, o0)) = find(a) else { continue };
            if seen[k0][o0] == 2 { continue } // the middle of an instruction already read
            starts.insert(a, (thumb, a, false));
            let (mut end, mut wild) = (a, false);
            let mut todo = vec![a]; let mut fresh = true;
            let mut c = Cur::new(e, Func { start: a, end: u64::MAX, thumb });
            while let Some(b) = todo.pop() {
                let mut ip = b;
                c.at.clear(); c.dead = false;
                loop {
                    if ip != a && known.contains(&ip) { end = end.max(ip); break }
                    let Some((k, o)) = find(ip) else { break };
                    let first = std::mem::take(&mut fresh) && ip == a; // a function may jump to its own start
                    if seen[k][o] != 0 && !first { end = end.max(ip); break }
                    let Some(i) = c.step(ip) else { break };
                    if seen[k][o] == 0 { seen[k][o] = 1; for q in &mut seen[k][o + 1..(o + i.len as usize).min(areas[k].len)] { *q = 2 } } else if !first { break }
                    end = end.max(i.next());
                    for &(t, kind) in i.refs() {
                        if !e.is_code(t) { continue }
                        let near = t == a || t > a && t < a + (1 << 16) && !starts.range(a + 1..=t).any(|_| true) && known.range(a + 1..=t).next().is_none();
                        match kind {
                            // BLX changes between ARM and Thumb.
                            Kind::Call => work.push(if arm { let blx = if thumb { e.slice(i.ip + 2, i.ip + 4).is_some_and(|h| h[1] & 0xd0 == 0xc0) } else { e.slice(i.ip + 3, i.ip + 4).is_some_and(|h| h[0] >> 1 == 0x7d) }; t | (thumb != blx) as u64 } else { t }),
                            Kind::Branch => if t != a && known.contains(&t) { work.push(t | (arm && thumb) as u64) } else if near || t < a && a - t < 1 << 12 { todo.push(t) },
                            Kind::Jump => if near { todo.push(t) } else { work.push(t | (arm && thumb) as u64) },
                            Kind::Addr => {}
                        }
                    }
                    if i.flow == Flow::IndJump { wild = true }
                    if matches!(i.flow, Flow::Jump | Flow::IndJump | Flow::Ret | Flow::Stop) { if e.arch == Arch::Mips && i.flow != Flow::Stop { end = end.max(i.next() + 4); if let Some((k, o)) = find(i.next()) { for q in &mut seen[k][o..(o + 4).min(areas[k].len)] { if *q == 0 { *q = 1 } } } } break }
                    ip = i.next();
                }
            }
            starts.insert(a, (thumb, end, wild));
        }
        round += 1;
        if round > 6 { break }
        // Pointers stored in data that lead to code nobody called directly.
        let fresh = |t: u64, seen: &Vec<Vec<u8>>| find(t & !(arm as u64)).is_some_and(|(k, o)| seen[k][o] == 0) && t & !(arm as u64) != 0 && (t & !(arm as u64)) % align == 0;
        if round == 1 {
            for (_, f) in e.fixups() { if let Fix::Ptr(p) = f && fresh(*p, &seen) && plausible(e, *p & !(arm as u64), arm && p & 1 != 0) { work.push(*p) } }
            if !e.pie || e.format == "raw image" {
                let p = e.arch.ptr();
                for s in e.segs.iter() { for o in (0..s.len.saturating_sub(p - 1)).step_by(p) {
                    if s.exec && find(s.va + o as u64).is_some_and(|(k, q)| seen[k][q] != 0) { continue }
                    let Ok(v) = e.word(s.off + o) else { break };
                    // In bare firmware every byte is in reach, so only accept pointers that look deliberate.
                    if v != 0 && e.is_code(v & !(arm as u64)) && fresh(v, &seen) && (!arm || v & 1 != 0 || e.format != "raw image") && prologue(e, e.slice(v & !(arm as u64), (v & !(arm as u64)) + 8).unwrap_or(b""), v & !(arm as u64)).is_some() && plausible(e, v & !(arm as u64), arm && v & 1 != 0) { work.push(v) }
                } }
            }
        } else {
            for (k, s) in areas.iter().enumerate() {
                let b = &e.data[s.off..s.off + s.len];
                let mut o = 0;
                while o < s.len {
                    if seen[k][o] != 0 { o += 1; continue }
                    let a = s.va + o as u64;
                    let edge = o == 0 || seen[k][o - 1] != 0 || matches!(b[o - 1], 0xcc | 0x90 | 0xc3 | 0x00) || !e.arch.x86();
                    if a % align == 0 && edge && let Some(t) = prologue(e, &b[o..], a) && plausible(e, a, t) { work.push(a | (arm && t) as u64); o += 16.min(s.len - o); continue }
                    o += align as usize;
                }
            }
        }
        if work.is_empty() && round > 1 { break }
    }
    // A function with a computed jump owns the cases after it, up to the next function.
    let keys: Vec<u64> = starts.keys().copied().collect();
    let mut out = vec![];
    for (n, &a) in keys.iter().enumerate() {
        let (thumb, end, wild) = starts[&a];
        let next = keys.get(n + 1).copied().unwrap_or(u64::MAX);
        let area = areas.iter().find(|s| a >= s.va && a - s.va < s.len as u64).map_or(end, |s| s.va + s.len as u64);
        let mut z = end.min(next).min(area);
        if wild && next != u64::MAX { z = next.min(area).min(z + (1 << 14)); }
        if z > a { out.push(Func { start: a, end: z, thumb }) }
    }
    out
}

/// A function as text, one line per instruction: address, bytes, instruction.
pub fn listing(e: &Elf, f: Func, limit: usize) -> Vec<(u64, u32, String)> {
    let Some(b) = e.slice(f.start, f.end) else { return vec![] };
    let mut out = vec![];
    if e.arch.x86() {
        use iced_x86::{Formatter, IntelFormatter};
        let mut fm = IntelFormatter::new();
        let o = fm.options_mut();
        o.set_hex_prefix("0x"); o.set_hex_suffix(""); o.set_uppercase_hex(false); o.set_branch_leading_zeros(false); o.set_space_after_operand_separator(true); o.set_show_branch_size(false); o.set_rip_relative_addresses(false);
        for x in Decoder::with_ip(if e.arch == Arch::X64 { 64 } else { 32 }, b, f.start, 0).into_iter().take(limit) { let mut s = String::new(); fm.format(&x, &mut s); out.push((x.ip(), x.len() as u32, s)) }
        return out;
    }
    use capstone::{Capstone, Endian, prelude::*};
    let end = if e.be { Endian::Big } else { Endian::Little };
    let cs = match e.arch {
        Arch::Arm64 => Capstone::new().arm64().mode(capstone::arch::arm64::ArchMode::Arm).build(),
        Arch::Arm => Capstone::new().arm().mode(if f.thumb { capstone::arch::arm::ArchMode::Thumb } else { capstone::arch::arm::ArchMode::Arm }).extra_mode([capstone::arch::arm::ArchExtraMode::V8].into_iter()).build(),
        Arch::Riscv64 => Capstone::new().riscv().mode(capstone::arch::riscv::ArchMode::RiscV64).extra_mode([capstone::arch::riscv::ArchExtraMode::RiscVC].into_iter()).build(),
        Arch::Riscv32 => Capstone::new().riscv().mode(capstone::arch::riscv::ArchMode::RiscV32).extra_mode([capstone::arch::riscv::ArchExtraMode::RiscVC].into_iter()).build(),
        Arch::Ppc => Capstone::new().ppc().mode(capstone::arch::ppc::ArchMode::Mode32).endian(end).build(),
        Arch::Ppc64 => Capstone::new().ppc().mode(capstone::arch::ppc::ArchMode::Mode64).endian(end).build(),
        _ => Capstone::new().mips().mode(capstone::arch::mips::ArchMode::Mips32).endian(end).build(),
    };
    let Ok(cs) = cs else { return out };
    let mut o = 0;
    while o < b.len() && out.len() < limit {
        let ip = f.start + o as u64;
        if let Ok(v) = cs.disasm_count(&b[o..], ip, 1) && let Some(x) = v.iter().next() { out.push((ip, x.bytes().len() as u32, format!("{} {}", x.mnemonic().unwrap_or("?"), x.op_str().unwrap_or("")).trim_end().replace('#', ""))); o += x.bytes().len(); continue }
        // Data between instructions, such as a literal pool.
        let n = if matches!(e.arch, Arch::Arm64 | Arch::Mips | Arch::Ppc | Arch::Ppc64) || !f.thumb && e.arch == Arch::Arm { 4 } else { 2 }.min(b.len() - o);
        out.push((ip, n as u32, format!(".bytes {}", b[o..o + n].iter().map(|x| format!("{x:02x}")).collect::<Vec<_>>().join(" "))));
        o += n;
    }
    out
}
