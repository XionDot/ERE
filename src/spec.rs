//! Behaviour of a function, written down as test cases no language can argue with.
//! Inputs are invented, steered by which branches the original takes, and the expected results
//! come from running the original machine code in the emulator.
use crate::{elf::{Arch, Elf, Func}, ir, lift, emu::{Av, Emu, Image, Stop}, facts, isa::{self, Flow}, scan};
use std::{collections::{BTreeMap}, fmt::Write as _, io::{Read, Write}, time::{Duration, Instant}};
use crate::fast::{HashMap, HashSet};

pub const SIGNATURE_HELP: &str = "A signature looks like  u32(start:u32, data:bytes, n:len(data))
  i8 u8 i16 u16 i32 u32 i64 u64 bool f32 f64   plain values
  str            NUL-terminated text          bytes          an input buffer
  len(x)         length of argument x         ref(u32)       pointer to a value, read and changed
  out(64)        buffer the function fills; also out(n) or out(n*2+16), sized by another argument
  inout(64)      buffer it reads and changes  =5             always this value; =0 for a null pointer
  Returns: a plain type, void, str, ptr (a position inside an argument), or sign (only below, equal or above zero).
  Add +printed to the return type to compare what it prints.";

#[derive(Clone, Debug, PartialEq)]
pub enum Ty { Int(usize, bool), Bool, F32, F64, Str, Bytes, Len(usize), Out(Size), InOut(Size), Ref(usize, bool), Fixed(u64), Void, Ptr, Sign }
#[derive(Clone, Debug, PartialEq)]
pub struct Size { arg: Option<usize>, times: u64, plus: u64 }
#[derive(Clone, Debug)]
pub struct Sig { pub ret: Ty, pub printed: bool, pub args: Vec<(String, Ty)>, pub text: String }

fn plain(s: &str) -> Option<Ty> {
    Some(match s { "bool" => Ty::Bool, "f32" | "float" => Ty::F32, "f64" | "double" => Ty::F64, _ => {
        let (sg, n) = if let Some(n) = s.strip_prefix('i') { (true, n) } else { (false, s.strip_prefix('u')?) };
        Ty::Int(match n { "8" => 1, "16" => 2, "32" => 4, "64" => 8, _ => return None }, sg)
    } })
}
impl Sig {
    pub fn parse(t: &str) -> Result<Sig, String> {
        let bad = |m: &str| format!("signature: {m}\n\n{SIGNATURE_HELP}");
        let (r, a) = t.trim().strip_suffix(')').and_then(|t| t.split_once('(')).ok_or_else(|| bad("expected  returntype(arguments)"))?;
        let (r, printed) = r.trim().strip_suffix("+printed").map_or((r.trim(), false), |r| (r, true));
        let ret = match r { "void" => Ty::Void, "str" => Ty::Str, "ptr" => Ty::Ptr, "sign" => Ty::Sign, _ => plain(r).ok_or_else(|| bad(&format!("unknown return type {r}")))? };
        let mut parts: Vec<String> = vec![String::new()];
        let mut depth = 0;
        for c in a.chars() { match c { '(' => depth += 1, ')' => depth -= 1, _ => {} } if c == ',' && depth == 0 { parts.push(String::new()) } else { parts.last_mut().unwrap().push(c) } }
        let parts: Vec<(String, String)> = parts.iter().map(|p| p.trim()).filter(|p| !p.is_empty()).enumerate().map(|(i, p)| p.split_once(':').map_or((format!("a{}", i + 1), p.to_string()), |(n, t)| (n.trim().to_string(), t.trim().to_string()))).collect();
        let find = |n: &str| parts.iter().position(|p| p.0 == n).ok_or_else(|| bad(&format!("no argument named {n}")));
        let size = |s: &str| -> Result<Size, String> {
            let s = s.replace(' ', "");
            let (m, plus) = match s.split_once('+') { Some((m, p)) => (m.to_string(), p.parse().map_err(|_| bad(&format!("bad size {s}")))?), None => (s.clone(), 0) };
            if let Ok(n) = m.parse::<u64>() { return Ok(Size { arg: None, times: 0, plus: n + plus }) }
            let (n, times) = m.split_once('*').map_or(Ok((m.as_str(), 1)), |(n, k)| k.parse().map(|k| (n, k)).map_err(|_| bad(&format!("bad size {s}"))))?;
            Ok(Size { arg: Some(find(n)?), times, plus })
        };
        let mut args = vec![];
        for (n, t) in &parts {
            let inner = |k: &str| t.strip_prefix(k).and_then(|x| x.strip_prefix('(')).and_then(|x| x.strip_suffix(')'));
            let ty = if let Some(x) = inner("len") { Ty::Len(find(x)?) } else if let Some(x) = inner("out") { Ty::Out(size(x)?) } else if let Some(x) = inner("inout") { Ty::InOut(size(x)?) }
                else if let Some(x) = inner("ref") { match plain(x) { Some(Ty::Int(n, s)) => Ty::Ref(n, s), _ => return Err(bad("ref takes an integer type")) } }
                else if let Some(x) = t.strip_prefix('=') { Ty::Fixed(x.trim_start_matches('=').parse::<i128>().map_err(|_| bad(&format!("bad constant {x}")))? as u64) }
                else { match t.as_str() { "str" => Ty::Str, "bytes" => Ty::Bytes, _ => plain(t).ok_or_else(|| bad(&format!("unknown type {t}")))? } };
            args.push((n.clone(), ty));
        }
        let s = Sig { ret, printed, args, text: t.trim().into() };
        if s.outputs().is_empty() { return Err(bad("nothing to compare: the function returns nothing and no argument is out, inout or ref")) }
        if s.args.iter().filter(|a| !matches!(a.1, Ty::F32 | Ty::F64)).count() > 12 { return Err(bad("more than 12 arguments")) }
        Ok(s)
    }
    /// Names of the values a rewrite has to print, in order.
    pub fn outputs(&self) -> Vec<(String, Ty)> {
        let mut v = vec![];
        if self.ret != Ty::Void { v.push(("return".into(), self.ret.clone())) }
        v.extend(self.args.iter().filter(|a| matches!(a.1, Ty::Out(_) | Ty::InOut(_) | Ty::Ref(..))).cloned());
        if self.printed { v.push(("printed".into(), Ty::Str)) }
        v
    }
    pub fn inputs(&self) -> Vec<(String, Ty)> { self.args.iter().filter(|a| !matches!(a.1, Ty::Fixed(_))).cloned().collect() }
    /// The contract every rewrite follows, in any language.
    pub fn protocol(&self) -> String {
        let form = |t: &Ty| match t { Ty::Str | Ty::Bytes | Ty::InOut(_) | Ty::Out(_) => "hex", Ty::F32 | Ty::F64 => "decimal, or nan, inf, -inf", Ty::Bool => "0 or 1", Ty::Ptr => "argument+offset, or null", Ty::Sign => "any number with the right sign", _ => "decimal" };
        let mut o = String::from("Read standard input line by line until it ends. Each line is one call; its fields are separated by a TAB, in this order:\n");
        for (n, t) in self.inputs() { let _ = writeln!(o, "  {n}: {}", match &t { Ty::Out(_) => "decimal, the size of this output buffer in bytes".to_string(), Ty::Int(b, s) => format!("decimal, {} {}-bit", if *s { "signed" } else { "unsigned" }, b * 8), _ => form(&t).to_string() }); }
        o.push_str("For each line print exactly one line with these fields, separated by a TAB, and flush at the end:\n");
        for (n, t) in self.outputs() { let _ = writeln!(o, "  {n}: {}{}", form(&t), match t { Ty::Out(_) | Ty::InOut(_) => ", the whole buffer afterwards (bytes the function leaves alone may hold anything)", Ty::Ref(..) => ", the value afterwards", Ty::Str if n == "return" => " of the text without its NUL, or null", _ => "" }); }
        o.push_str("Hex is two digits per byte with no separators. An empty buffer or text is written as a single -.\n");
        o
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Val { Int(u64), Num(f64), Data(Vec<u8>) }
/// One output: a value, or bytes of which only the known ones are compared.
#[derive(Clone, Debug, PartialEq)]
pub enum Want { Int(u64, usize, bool), Num(f64, bool), Data(Vec<Option<u8>>), Null, Text(String), Sign(i32) }
#[derive(Clone, Debug)]
pub struct Case { pub input: Vec<Val>, pub want: Vec<Want> }

pub fn hex(b: &[u8]) -> String { if b.is_empty() { "-".into() } else { b.iter().map(|x| format!("{x:02x}")).collect() } }
fn num(v: f64) -> String { if v.is_nan() { "nan".into() } else if v.is_infinite() { if v > 0.0 { "inf" } else { "-inf" }.into() } else { format!("{v:?}") } }
fn int(v: u64, n: usize, s: bool) -> String { let sh = 64 - n * 8; if s { (((v << sh) as i64) >> sh).to_string() } else { ((v << sh) >> sh).to_string() } }
impl Want {
    pub fn show(&self) -> String {
        match self { Want::Int(v, n, s) => int(*v, *n, *s), Want::Num(v, _) => num(*v), Want::Null => "null".into(), Want::Text(t) => t.clone(), Want::Sign(s) => ["negative", "0", "positive"][(s + 1) as usize].into(),
            Want::Data(d) => if d.is_empty() { "-".into() } else { d.iter().map(|b| b.map_or("..".into(), |b| format!("{b:02x}"))).collect() } }
    }
    fn matches(&self, got: &str, tol: f64) -> bool {
        let got = got.trim();
        match self {
            Want::Int(v, n, _) => { let g = match got { "true" => Some(1), "false" => Some(0), _ => got.parse::<i128>().ok() }; let m = if *n == 8 { u64::MAX } else { (1 << (n * 8)) - 1 }; g.is_some_and(|g| (g as u64 ^ v) & m == 0 && (-(1i128 << 63)..1i128 << 64).contains(&g)) }
            Want::Num(v, single) => match got.to_ascii_lowercase().trim_start_matches('+') { "nan" | "-nan" => v.is_nan(), g => g.replace("infinity", "inf").parse::<f64>().is_ok_and(|g| { let g = if *single { g as f32 as f64 } else { g }; g == *v || (tol > 0.0 && (g - v).abs() <= tol * v.abs().max(1e-300)) }) },
            Want::Null => got == "null",
            Want::Text(t) => got == t,
            Want::Sign(s) => got.parse::<i128>().is_ok_and(|g| g.signum() as i32 == *s),
            Want::Data(d) => { let g = if got == "-" { "" } else { got }; let g = g.as_bytes(); g.len() % 2 == 0 && g.len() / 2 <= d.len() && d.iter().enumerate().all(|(k, b)| match b { None => true, Some(b) => g.get(k * 2..k * 2 + 2).and_then(|h| std::str::from_utf8(h).ok()).and_then(|h| u8::from_str_radix(h, 16).ok()) == Some(*b) }) }
        }
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15); let mut z = self.0; z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9); z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb); z ^ z >> 31 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n.max(1) as u64) as usize }
    fn one<T: Copy>(&mut self, v: &[T]) -> T { v[self.below(v.len())] }
}

pub struct Runner<'a> { pub sig: Sig, m: Emu<'a>, f: Func }
pub enum Ran { Case(Vec<Want>), Skip(String) }
impl<'a> Runner<'a> {
    pub fn new(im: &'a Image<'a>, f: Func, sig: Sig) -> Self { Runner { sig, m: Emu::new(im), f } }
    fn size(&self, s: &Size, input: &[Val]) -> u64 {
        let v = s.arg.map_or(0, |k| match (&self.sig.args[k].1, &input[k]) { (Ty::Len(j), _) => match &input[*j] { Val::Data(d) => d.len() as u64, _ => 0 }, (Ty::Int(4, true), Val::Int(v)) => (*v as i32).max(0) as u64, (_, Val::Int(v)) => *v, (_, Val::Data(d)) => d.len() as u64, _ => 0 });
        (v.min(1 << 20) * s.times + s.plus).min(1 << 22)
    }
    fn once(&mut self, input: &[Val], fill: u8) -> Result<Vec<Want>, Stop> {
        self.m.reset(fill);
        let mut args: Vec<Av> = vec![];
        let mut at = vec![0u64; input.len()];
        let lens: Vec<u64> = self.sig.args.iter().map(|a| match &a.1 { Ty::Out(s) | Ty::InOut(s) => self.size(s, input), _ => 0 }).collect();
        for (k, v) in input.iter().enumerate() {
            let ty = self.sig.args[k].1.clone();
            let w = match (&ty, v) {
                (Ty::Str, Val::Data(d)) => { let mut d = d.clone(); d.push(0); self.m.put(&d)? }
                (Ty::Bytes, Val::Data(d)) => self.m.put(d)?,
                (Ty::Len(j), _) => match &input[*j] { Val::Data(d) => d.len() as u64, _ => 0 },
                (Ty::Out(_), _) => self.m.place(lens[k])?,
                (Ty::InOut(_), Val::Data(d)) => { let mut d = d.clone(); d.resize(lens[k] as usize, 0); self.m.put(&d)? }
                (Ty::Ref(n, _), Val::Int(v)) => self.m.put(&v.to_le_bytes()[..*n])?,
                (Ty::Fixed(v), _) => *v,
                (Ty::F64, Val::Num(v)) => { args.push(Av::D(v.to_bits())); continue }
                (Ty::F32, Val::Num(v)) => { args.push(Av::F((*v as f32).to_bits() as u64)); continue }
                (Ty::Int(8, _), Val::Int(v)) => { at[k] = *v; args.push(Av::Wide(*v)); continue }
                (Ty::Int(n, sg), Val::Int(v)) => { at[k] = *v; let a = self.m.widen(*v, *n, *sg); args.push(a); continue }
                (_, Val::Int(v)) => *v,
                _ => 0,
            };
            at[k] = w;
            args.push(Av::Int(w));
        }
        match self.m.call(self.f.entry(), &args) { Stop::Returned => {} s => return Err(s) }
        let mut o = vec![];
        let rax = self.m.result(matches!(self.sig.ret, Ty::Int(8, _)));
        match self.sig.ret.clone() {
            Ty::Void => {}
            Ty::Int(n, s) => o.push(Want::Int(rax & if n == 8 { u64::MAX } else { (1 << (n * 8)) - 1 }, n, s)),
            Ty::Bool => o.push(Want::Int(rax & 0xff, 1, false)),
            Ty::Sign => o.push(Want::Sign((rax as i32).signum())),
            Ty::F64 => o.push(Want::Num(f64::from_bits(self.m.float_result(true)), false)),
            Ty::F32 => o.push(Want::Num(f32::from_bits(self.m.float_result(false) as u32) as f64, true)),
            Ty::Str => o.push(if rax == 0 { Want::Null } else { Want::Text(hex(&self.m.cstr(rax)?)) }),
            _ => o.push(if rax == 0 { Want::Null } else {
                let hit = (0..input.len()).find(|&k| { let n = match &input[k] { Val::Data(d) => d.len() as u64 + 1, _ => lens[k] }; at[k] != 0 && matches!(self.sig.args[k].1, Ty::Str | Ty::Bytes | Ty::Out(_) | Ty::InOut(_)) && rax >= at[k] && rax <= at[k] + n.max(lens[k]) });
                match hit { Some(k) => Want::Text(format!("{}+{}", self.sig.args[k].0, rax - at[k])), None => return Err(Stop::Unsupported("a returned pointer that is not inside any argument".into())) }
            }),
        }
        for k in 0..input.len() {
            match self.sig.args[k].1 {
                Ty::Out(_) | Ty::InOut(_) => o.push(Want::Data(self.m.bytes(at[k], lens[k])?.into_iter().map(Some).collect())),
                Ty::Ref(n, s) => o.push(Want::Int(self.m.read(at[k], n)?, n, s)),
                _ => {}
            }
        }
        if self.sig.printed { o.push(Want::Text(hex(&self.m.out))) }
        Ok(o)
    }
    /// Run again with different rubbish in unused memory. A result that changes is not behaviour to copy.
    fn twice(&mut self, input: &[Val], a: Vec<Want>) -> Ran {
        let b = match self.once(input, 0xa5) { Ok(b) => b, Err(s) => return Ran::Skip(s.text()) };
        let mut o = vec![];
        for (x, y) in a.into_iter().zip(b) {
            o.push(match (x, y) {
                (Want::Data(x), Want::Data(y)) => Want::Data(x.into_iter().zip(y).map(|(p, q)| if p == q { p } else { None }).collect()),
                (x, y) if x == y || matches!((&x, &y), (Want::Num(p, _), Want::Num(q, _)) if p.is_nan() && q.is_nan()) => x,
                _ => return Ran::Skip("result depends on uninitialised memory or an address".into()),
            })
        }
        Ran::Case(o)
    }
}

pub struct Spec { pub cases: Vec<Case>, pub ran: usize, pub skipped: BTreeMap<String, usize>, pub covered: (usize, usize), pub inside: usize, pub missed: Vec<(u64, u64)>, pub libs: Vec<String>, pub globals: bool }

/// The function, the pieces split off from it, and the functions of this file it calls.
fn body(e: &Elf, f: Func) -> Vec<Func> {
    let (mut v, mut size) = (vec![f], 0);
    let mut k = 0;
    while k < v.len() && v.len() < 60 && size < 100_000 {
        let g = v[k];
        isa::each(e, g, |i| { size += 1; if matches!(i.flow, Flow::Call | Flow::Jump | Flow::Branch) { let t = i.refs()[0].0; if !(t >= g.start && t < g.end) && !e.is_stub(t) && let Some(p) = e.func_at(t) && !v.contains(&p) { v.push(p) } } });
        k += 1;
    }
    v
}

pub fn make(e: &Elf, f: Func, sig: Sig, count: usize, seed: u64, budget: Duration) -> Result<Spec, String> {
    let im = Image::new(e)?;
    let mut r = Runner::new(&im, f, sig.clone());
    let mut g = Rng(seed);
    // Numbers and text that appear in the code itself are the best guesses at interesting inputs.
    let parts = body(e, f);
    let t = facts::Text::new(e);
    let (mut ints, mut words): (Vec<u64>, Vec<Vec<u8>>) = (vec![0, 1, 2, 3, 7, 8, 9, 10, 16, 31, 32, 63, 64, 100, 127, 128, 255, 256, 1000, 0x7fff, 0x8000, 0xffff, 0x10000, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, u64::MAX, 1 << 63, i64::MAX as u64], vec![]);
    let mut code: Vec<(u64, usize, bool)> = vec![];
    for p in &parts {
        let mut num = |v: u64| if ints.len() < 400 && !ints.contains(&v) { ints.push(v) };
        if e.arch == Arch::X64 {
            let Some(b) = e.slice(p.start, p.end) else { continue };
            for i in iced_x86::Decoder::with_ip(64, b, p.start, 0) {
                code.push((i.ip(), i.len(), i.flow_control() != iced_x86::FlowControl::Next));
                for k in 0..i.op_count() { if matches!(i.op_kind(k), iced_x86::OpKind::Immediate8 | iced_x86::OpKind::Immediate8to32 | iced_x86::OpKind::Immediate8to64 | iced_x86::OpKind::Immediate16 | iced_x86::OpKind::Immediate32 | iced_x86::OpKind::Immediate32to64 | iced_x86::OpKind::Immediate64) { num(i.immediate(k)) } }
            }
        } else {
            let mut at = p.start;
            while at < p.end && let Some(s) = lift::one(e, at | p.thumb as u64) {
                fn dig(x: &ir::E, num: &mut dyn FnMut(u64)) { if let ir::E::K(v) = x { num(*v) } x.parts(&mut |q| dig(q, num)) }
                for c in &s.code { match c { ir::S::Set(_, x) | ir::S::Br(x, _) => dig(x, &mut num), ir::S::Fl(_, f) => { dig(&f.a, &mut num); dig(&f.b, &mut num) } _ => {} } }
                let next = s.next & !((e.arch == Arch::Arm) as u64);
                code.push((at, (next - at) as usize, s.end));
                at = next;
            }
        }
        isa::each(e, *p, |i| for (a, k) in i.refs() { if *k == scan::Kind::Addr && let Some(s) = t.c(*a) && s.len() < 40 && words.len() < 60 { words.push(s.as_bytes().to_vec()) } });
    }
    let int = |g: &mut Rng, ints: &[u64]| match g.below(8) { 0 | 1 => g.one(ints), 2 => g.one(ints).wrapping_add(g.below(3) as u64).wrapping_sub(1), 3 | 4 => g.below(256) as u64, 5 => g.next() & 0xffff, 6 => g.next() >> g.below(64), _ => g.next() };
    let real = |g: &mut Rng| match g.below(8) { 0 => g.one(&[0.0, -0.0, 1.0, -1.0, 0.5, 2.0, 1e-300, 1e300, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 3.5, 2.5, -0.5]), 1 => f64::from_bits(g.next()), 2 | 3 => (g.below(2001) as f64 - 1000.0) / 4.0, _ => (g.next() >> 11) as f64 / (1u64 << 53) as f64 * g.one(&[1.0, -1.0, 10.0, -100.0, 1e6]) };
    let data = |g: &mut Rng, ints: &[u64], words: &[Vec<u8>], text: bool| -> Vec<u8> {
        let n = match g.below(10) { 0 => 0, 1..=5 => g.below(17), 6 | 7 => g.below(80), 8 => g.one(&[15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128]), _ => g.below(700) };
        let style = g.below(7);
        let mut v: Vec<u8> = (0..n).map(|_| match style { 0 if !text => g.next() as u8, 1 => g.one(b"0123456789"), 2 => g.one(b"ab \t-_./"), 3 => g.one(ints) as u8, 4 => g.one(b"0123456789abcdefABCDEFxX+-. "), 5 => g.one(b"\"'\\%&=;:,<>()[]{}#@!?*|~^$"), _ => 32 + g.below(95) as u8 }).collect();
        if !words.is_empty() && g.below(3) == 0 { let w = g.one(&(0..words.len()).collect::<Vec<_>>()); let at = g.below(v.len() + 1); v.splice(at..at, words[w].iter().copied()); }
        if text { v.retain(|b| *b != 0) }
        v
    };
    let fresh = |g: &mut Rng, ints: &[u64], words: &[Vec<u8>]| -> Vec<Val> { sig.args.iter().map(|a| match &a.1 { Ty::Int(..) | Ty::Ref(..) => Val::Int(int(g, ints)), Ty::Bool => Val::Int(g.below(2) as u64), Ty::F32 => Val::Num(real(g) as f32 as f64), Ty::F64 => Val::Num(real(g)), Ty::Str => Val::Data(data(g, ints, words, true)), Ty::Bytes => Val::Data(data(g, ints, words, false)), Ty::InOut(s) => Val::Data(if s.arg.is_none() { (0..s.plus).map(|_| if g.below(2) == 0 { g.next() as u8 } else { 0 }).collect() } else { data(g, ints, words, false) }), Ty::Fixed(v) => Val::Int(*v), _ => Val::Int(0) }).collect() };
    let sized: HashSet<usize> = sig.args.iter().filter_map(|a| match &a.1 { Ty::Out(s) | Ty::InOut(s) => s.arg, _ => None }).collect();
    let tidy = |v: &mut Vec<Val>| for k in 0..v.len() {
        // An integer that sets a buffer's size has to stay a size.
        if sized.contains(&k) && let (Ty::Int(..), Val::Int(x)) = (&sig.args[k].1, &mut v[k]) { *x %= 600 }
        match (&sig.args[k].1, &mut v[k]) { (Ty::Int(n, _) | Ty::Ref(n, _), Val::Int(x)) if *n < 8 => *x &= (1 << (n * 8)) - 1, (Ty::Str, Val::Data(d)) => d.retain(|b| *b != 0), (Ty::InOut(s), Val::Data(d)) if s.arg.is_none() => d.resize(s.plus as usize, 0), _ => {} }
    };
    let start = Instant::now();
    let (mut skipped, mut keep, mut rest, mut seen_in): (BTreeMap<String, usize>, Vec<Case>, Vec<Case>, HashSet<String>) = (BTreeMap::new(), vec![], vec![], HashSet::default());
    let mut pool: Vec<Vec<Val>> = vec![];
    let mut queue: Vec<Vec<Val>> = vec![];
    let mut tried: HashSet<(usize, u64)> = HashSet::default();
    let mut ran = 0;
    let mut idle = 0;
    while start.elapsed() < budget && (idle < 4000 || rest.len() + keep.len() < count) && ran < 400_000 {
        let mut v = if let Some(v) = queue.pop() { v } else if pool.is_empty() || g.below(4) == 0 { fresh(&mut g, &ints, &words) } else {
            let mut v = pool[g.below(pool.len())].clone();
            for _ in 0..1 + g.below(3) {
                if v.is_empty() { break }
                let k = g.below(v.len());
                let text = sig.args[k].1 == Ty::Str;
                match &mut v[k] {
                    Val::Int(x) => *x = match g.below(5) { 0 => x.wrapping_add(1), 1 => x.wrapping_sub(1), 2 => *x ^ 1 << g.below(64), _ => int(&mut g, &ints) },
                    Val::Num(x) => *x = if g.below(3) == 0 { -*x } else { real(&mut g) },
                    Val::Data(d) => match g.below(8) {
                        0 => *d = data(&mut g, &ints, &words, text),
                        1 if !d.is_empty() => { let a = g.below(d.len()); d.truncate(a) }
                        2 if !d.is_empty() => { let a = g.below(d.len()); d.remove(a); }
                        3 => { let w = data(&mut g, &ints, &words, text); let a = g.below(d.len() + 1); d.splice(a..a, w.into_iter().take(12)); }
                        4 if !words.is_empty() => { let w = words[g.below(words.len())].clone(); let a = g.below(d.len() + 1); d.splice(a..a, w); }
                        5 if !d.is_empty() => { let a = g.below(d.len()); let b = d[a]; let n = g.below(20); d.splice(a..a, std::iter::repeat_n(b, n)); }
                        _ if !d.is_empty() => { let a = g.below(d.len()); d[a] = if g.below(2) == 0 { g.one(&ints) as u8 } else { 32 + g.below(95) as u8 } }
                        _ => d.push(g.one(&ints) as u8),
                    },
                }
            }
            v
        };
        tidy(&mut v);
        ran += 1;
        idle += 1;
        let (before, known) = (r.m.edges.len() + r.m.starts.len(), r.m.calls.len());
        let first = r.once(&v, 0);
        let news = r.m.edges.len() + r.m.starts.len() > before;
        // What the code compared against what: put the other side into the input and try again.
        let seen = std::mem::take(&mut r.m.seen);
        for &(a, b) in seen.iter().take(64) {
            if tried.len() > 20_000 || queue.len() > 200 { break }
            for k in 0..v.len() {
                match &v[k] {
                    Val::Int(x) if a != 0 && (*x == a || *x & 0xffff_ffff == a || *x & 0xff == a) && tried.insert((k, b)) => for d in [0, 1, u64::MAX] { let mut w = v.clone(); w[k] = Val::Int(b.wrapping_add(d)); queue.push(w) },
                    Val::Data(d) if a < 256 && b < 256 && b != 0 => if let Some(p) = d.iter().position(|q| *q as u64 == a) && tried.insert((k + 100 + p.min(40) * 100, b)) { let mut w = d.clone(); w[p] = b as u8; let mut n = v.clone(); n[k] = Val::Data(w); queue.push(n) },
                    Val::Data(d) if a == d.len() as u64 && b < 2000 && tried.insert((k + 50, b)) => for n in [b, b + 1, b.saturating_sub(1)] { let mut w = d.clone(); w.resize(n as usize, b'a'); let mut x = v.clone(); x[k] = Val::Data(w); queue.push(x) },
                    _ => {}
                }
            }
        }
        let _ = known;
        let done = match first { Err(s) => Ran::Skip(s.text()), Ok(a) if news || rest.len() < count => r.twice(&v, a), Ok(_) => continue };
        match done {
            Ran::Skip(s) => { let s = s.split(" at 0x").next().unwrap().split(" (0x").next().unwrap().to_string(); *skipped.entry(s).or_default() += 1; if news { pool.push(v) } }
            Ran::Case(want) => {
                if news { idle = 0; pool.push(v.clone()) }
                if pool.len() > 4000 { pool.remove(0); }
                if !seen_in.insert(format!("{v:?}")) { continue }
                (if news { &mut keep } else { &mut rest }).push(Case { input: v, want })
            }
        }
    }
    let spare = count.saturating_sub(keep.len());
    keep.extend(rest.into_iter().take(spare));
    // Which instructions never ran.
    let mut hit = HashSet::default();
    let ix: HashMap<u64, usize> = code.iter().enumerate().map(|(k, c)| (c.0, k)).collect();
    let bit = !(e.arch == Arch::Arm) as u64 | !1;
    for s in &r.m.starts { let s = &(s & bit); if let Some(&k) = ix.get(s) { for c in &code[k..] { hit.insert(c.0); if c.2 { break } } } }
    // Count the function itself and whatever part of this file it really ran: a function that only
    // passes work on is not covered because its own three instructions were.
    let own: Vec<Func> = parts.iter().copied().filter(|p| *p == f || r.m.starts.iter().any(|a| *a >= p.start && *a < p.end)).collect();
    code.retain(|c| own.iter().any(|p| c.0 >= p.start && c.0 < p.end));
    // Padding after the end of a path is not code.
    let real_code: Vec<&(u64, usize, bool)> = code.iter().filter(|c| !e.arch.x86() || e.slice(c.0, c.0 + c.1 as u64).is_none_or(|b| !(b[0] == 0x90 || b[0] == 0xcc || (b.contains(&0x0f) && b.contains(&0x1f)) || b == [0x66, 0x90]))).collect();
    let mut missed: Vec<(u64, u64)> = vec![];
    for c in &real_code { if !hit.contains(&c.0) { match missed.last_mut() { Some(l) if l.1 == c.0 => l.1 += c.1 as u64, _ => missed.push((c.0, c.0 + c.1 as u64)) } } }
    let mut libs: Vec<String> = r.m.calls.iter().cloned().collect();
    libs.sort();
    Ok(Spec { cases: keep, ran, skipped, inside: own.len() - 1, covered: (real_code.iter().filter(|c| hit.contains(&c.0)).count(), real_code.len()), missed, libs, globals: !r.m.globals.is_empty() })
}

pub fn line(sig: &Sig, c: &Case) -> String {
    let mut o = vec![];
    for (k, v) in c.input.iter().enumerate() {
        o.push(match (&sig.args[k].1, v) {
            (Ty::Fixed(_), _) => continue,
            (Ty::Len(j), _) => match &c.input[*j] { Val::Data(d) => d.len().to_string(), _ => "0".into() },
            (Ty::Out(_), _) => { let n = sig.outputs().iter().position(|x| x.0 == sig.args[k].0).map_or(0, |p| match &c.want[p] { Want::Data(d) => d.len(), _ => 0 }); n.to_string() }
            (Ty::InOut(_), Val::Data(d)) => { let n = sig.outputs().iter().position(|x| x.0 == sig.args[k].0).map_or(0, |p| match &c.want[p] { Want::Data(d) => d.len(), _ => 0 }); let mut d = d.clone(); d.resize(n, 0); hex(&d) }
            (Ty::Int(n, s) | Ty::Ref(n, s), Val::Int(v)) => int(*v, *n, *s),
            (_, Val::Int(v)) => v.to_string(),
            (Ty::F32, Val::Num(v)) => num(*v as f32 as f64),
            (_, Val::Num(v)) => num(*v),
            (_, Val::Data(d)) => hex(d),
        });
    }
    o.join("\t")
}
/// A case the way a person reads it: names, and text where bytes are text.
pub fn readable(sig: &Sig, c: &Case) -> String {
    let fields = line(sig, c);
    let mut o = String::new();
    for ((n, _), f) in sig.inputs().iter().zip(fields.split('\t')) {
        let k = sig.args.iter().position(|a| &a.0 == n).unwrap();
        let t = match &c.input[k] { Val::Data(d) if !d.is_empty() && d.iter().all(|b| (32..127).contains(b)) => format!(" {}", crate::js(facts::clip(std::str::from_utf8(d).unwrap(), 60).as_bytes())), _ => String::new() };
        let _ = write!(o, "{n}={}{t}  ", facts::clip(f, 120));
    }
    o.trim_end().into()
}

impl Spec {
    pub fn summary(&self) -> String {
        let (a, b) = self.covered;
        let mut o = format!("{} test cases from {} runs of the original, covering {a} of {b} instructions ({:.0}%) in it{}\n", self.cases.len(), self.ran, 100.0 * a as f64 / b.max(1) as f64, match self.inside { 0 => String::new(), 1 => " and the function it calls".into(), n => format!(" and the {n} functions it calls") });
        if !self.missed.is_empty() { let n: usize = self.missed.len(); let _ = writeln!(o, "never reached, so NOT tested: {}{}", self.missed.iter().take(6).map(|m| format!("{:#x}-{:#x}", m.0, m.1)).collect::<Vec<_>>().join(", "), if n > 6 { format!(" and {} more places", n - 6) } else { String::new() }); }
        let mut s: Vec<_> = self.skipped.iter().collect();
        s.sort_by_key(|x| std::cmp::Reverse(*x.1));
        for (k, n) in s.iter().take(4) { let _ = writeln!(o, "left out {n} runs: {k}"); }
        if !self.libs.is_empty() { let _ = writeln!(o, "library calls it made: {}", self.libs.join(", ")); }
        if self.globals { o.push_str("it also changes the program's global data, which these cases do not compare\n") }
        o
    }
}

pub struct Verdict { pub total: usize, pub failed: Vec<usize>, pub got: Vec<Option<String>>, pub trouble: Option<String> }
impl Verdict {
    pub fn text(&self, sig: &Sig, spec: &Spec, show: usize) -> String {
        let mut o = String::new();
        if self.failed.is_empty() { let _ = writeln!(o, "PASS: all {} cases match the original", self.total); } else { let _ = writeln!(o, "FAIL: {} of {} cases differ from the original", self.failed.len(), self.total); }
        if let Some(t) = &self.trouble { let _ = writeln!(o, "{t}"); }
        // The shortest inputs explain a mistake best.
        let mut f = self.failed.clone();
        f.sort_by_key(|&k| line(sig, &spec.cases[k]).len());
        for &k in f.iter().take(show) {
            let c = &spec.cases[k];
            let _ = writeln!(o, "\ninput     {}", readable(sig, c));
            let got: Vec<&str> = self.got[k].as_deref().map_or(vec![], |g| g.split('\t').collect());
            for (j, (n, _)) in sig.outputs().iter().enumerate() {
                let g = got.get(j).copied();
                if g.is_some_and(|g| c.want[j].matches(g, 0.0)) { continue }
                let _ = writeln!(o, "{n:<9} original {}\n          rewrite  {}", facts::clip(&c.want[j].show(), 200), g.map_or("(nothing)".into(), |g| facts::clip(g, 200)));
            }
        }
        o
    }
}

/// Feed every case to a program and compare. The program can be written in anything.
pub fn judge(sig: &Sig, spec: &Spec, cmd: &mut std::process::Command, tol: f64, limit: Duration) -> Result<Verdict, String> {
    use std::process::Stdio;
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| format!("could not start the rewrite: {e}"))?;
    let input: String = spec.cases.iter().map(|c| line(sig, c) + "\n").collect();
    let mut i = child.stdin.take().unwrap();
    let w = std::thread::spawn(move || { let _ = i.write_all(input.as_bytes()); });
    let (mut so, mut se) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
    let r = std::thread::spawn(move || { let mut b = vec![]; let _ = so.by_ref().take(1 << 28).read_to_end(&mut b); b });
    let q = std::thread::spawn(move || { let mut b = vec![]; let _ = se.by_ref().take(1 << 16).read_to_end(&mut b); b });
    let start = Instant::now();
    let mut late = false;
    let status = loop { if let Some(s) = child.try_wait().map_err(|e| e.to_string())? { break Some(s) } if start.elapsed() > limit { late = true; let _ = child.kill(); let _ = child.wait(); break None } std::thread::sleep(Duration::from_millis(2)) };
    let out = r.join().unwrap_or_default();
    let err = q.join().unwrap_or_default();
    drop(w);
    let out = String::from_utf8_lossy(&out);
    let lines: Vec<&str> = out.lines().collect();
    let n = sig.outputs().len();
    let mut v = Verdict { total: spec.cases.len(), failed: vec![], got: vec![], trouble: None };
    for (k, c) in spec.cases.iter().enumerate() {
        let g = lines.get(k);
        let ok = g.is_some_and(|g| { let f: Vec<&str> = g.split('\t').collect(); f.len() == n && c.want.iter().zip(f).all(|(w, g)| w.matches(g, tol)) });
        if !ok { v.failed.push(k) }
        v.got.push(g.map(|g| g.to_string()));
    }
    let tail = { let e = String::from_utf8_lossy(&err); let l: Vec<&str> = e.lines().collect(); l[l.len().saturating_sub(12)..].join("\n") };
    if late { v.trouble = Some(format!("the rewrite was stopped after {} seconds, with {} of {} answers printed", limit.as_secs(), lines.len(), v.total)) }
    else if lines.len() != v.total || !status.is_some_and(|s| s.success()) { v.trouble = Some(format!("the rewrite printed {} lines for {} cases and {}{}", lines.len(), v.total, status.map_or("was stopped".into(), |s| s.code().map_or("crashed".into(), |c| format!("exited with code {c}"))), if tail.is_empty() { String::new() } else { format!("\n{tail}") })) }
    if v.failed.is_empty() && v.trouble.is_some() && lines.len() > v.total { v.failed.push(0) }
    Ok(v)
}
