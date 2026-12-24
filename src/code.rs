//! Bytecode: Python .pyc, Java .class (alone or in a .jar), WebAssembly .wasm.
//! Each becomes a list of functions with a readable listing, what they call and the text they use.
use crate::fast::{HashMap};
use std::fmt::Write as _;

pub struct CFn { pub name: String, pub at: u64, pub size: usize, pub line: Option<u32>, pub text: Vec<String>, pub calls: Vec<String>, pub strings: Vec<String> }
pub struct Program { pub kind: String, pub detail: Vec<String>, pub funcs: Vec<CFn> }
type R<T> = Result<T, String>;

pub fn is(d: &[u8]) -> bool { d.starts_with(b"\0asm\x01\0\0\0") || java(d) || python(d).is_some() }
fn java(d: &[u8]) -> bool { d.len() > 10 && d.starts_with(&[0xca, 0xfe, 0xba, 0xbe]) && (45..=80).contains(&u16::from_be_bytes([d[6], d[7]])) }
fn python(d: &[u8]) -> Option<u8> {
    if d.len() < 20 || d[2..4] != [13, 10] { return None }
    Some(match u16::from_le_bytes([d[0], d[1]]) { 3360..=3379 => 6, 3390..=3394 => 7, 3400..=3413 => 8, 3420..=3425 => 9, 3430..=3439 => 10, 3450..=3495 => 11, 3500..=3531 => 12, 3550..=3571 => 13, 3600..=3627 => 14, _ => return None })
}
pub fn open(d: &[u8]) -> Option<R<Program>> { Some(if d.starts_with(b"\0asm\x01\0\0\0") { wasm(d) } else if java(d) { class(d) } else { let v = python(d)?; pyc(d, v) }) }
fn quote(s: &str) -> String { let s: String = if s.chars().count() > 100 { s.chars().take(100).chain("…".chars()).collect() } else { s.into() }; serde_json::to_string(&s).unwrap_or_default() }
fn note(v: &mut Vec<String>, s: String) { if !v.contains(&s) { v.push(s) } }

// Python ------------------------------------------------------------------------------------------------
#[derive(Clone, Debug)]
enum P { None, Bool(bool), Ellipsis, Int(String), Float(f64), Complex(f64, f64), Str(String), Bytes(Vec<u8>), Seq(char, Vec<P>), Dict, Code(std::rc::Rc<Code>) }
#[derive(Debug, Default)]
struct Code { name: String, args: u32, first: u32, code: Vec<u8>, consts: Vec<P>, names: Vec<String>, locals: Vec<String>, cells: Vec<String>, at: usize }
impl P {
    fn show(&self) -> String { match self {
        P::None => "None".into(), P::Bool(b) => if *b { "True" } else { "False" }.into(), P::Ellipsis => "...".into(), P::Int(s) => s.clone(), P::Float(f) => format!("{f:?}"), P::Complex(a, b) => format!("({a}+{b}j)"),
        P::Str(s) => quote(s), P::Bytes(b) => format!("b\"{}\"", b.iter().take(60).map(|c| if (32..127).contains(c) && *c != b'"' && *c != b'\\' { (*c as char).to_string() } else { format!("\\x{c:02x}") }).collect::<String>()),
        P::Seq(k, v) => { let (a, b) = match k { '(' => ("(", ")"), '[' => ("[", "]"), _ => ("{", "}") }; format!("{a}{}{}{b}", v.iter().take(12).map(P::show).collect::<Vec<_>>().join(", "), if v.len() > 12 { ", …" } else if v.len() == 1 && *k == '(' { "," } else { "" }) }
        P::Dict => "{…}".into(), P::Code(c) => format!("<code {}>", c.name) } }
    fn strs(&self) -> Vec<String> { if let P::Seq(_, v) = self { v.iter().map(|p| if let P::Str(s) = p { s.clone() } else { String::new() }).collect() } else { vec![] } }
}
struct M<'a> { d: &'a [u8], p: usize, refs: Vec<P>, v: u8, deep: usize }
impl M<'_> {
    fn n(&mut self, n: usize) -> R<&[u8]> { let s = self.d.get(self.p..self.p.saturating_add(n)).ok_or("this .pyc ends too early")?; self.p += n; Ok(s) }
    fn u8(&mut self) -> R<u8> { Ok(self.n(1)?[0]) }
    fn u16(&mut self) -> R<u16> { let b = self.n(2)?; Ok(u16::from_le_bytes([b[0], b[1]])) }
    fn u32(&mut self) -> R<u32> { let b = self.n(4)?; Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]])) }
    fn f64(&mut self) -> R<f64> { let b = self.n(8)?; Ok(f64::from_le_bytes(b.try_into().unwrap())) }
    fn seq(&mut self, k: char, n: usize) -> R<P> { if n > self.d.len() { return Err("this .pyc is damaged".into()) } let mut v = Vec::with_capacity(n.min(4096)); for _ in 0..n { v.push(self.get()?) } Ok(P::Seq(k, v)) }
    fn get(&mut self) -> R<P> {
        self.deep += 1; if self.deep > 200 { return Err("this .pyc nests too deeply".into()) }
        let at = self.p; let t = self.u8()?; let flag = t & 0x80 != 0; let t = t & 0x7f;
        let slot = self.refs.len(); if flag { self.refs.push(P::None) }
        let r = match t {
            b'0' | b'N' => P::None, b'T' => P::Bool(true), b'F' => P::Bool(false), b'.' | b'S' => P::Ellipsis,
            b'i' => P::Int((self.u32()? as i32).to_string()),
            b'l' => { let n = self.u32()? as i32; let mut v: Vec<u32> = vec![0]; let mut d = vec![]; for _ in 0..n.unsigned_abs() { d.push(self.u16()? as u32) }
                for x in d.iter().rev() { let mut c = *x as u64; for w in v.iter_mut() { c += (*w as u64) << 15; *w = c as u32; c >>= 32 } if c > 0 { v.push(c as u32) } }
                P::Int(format!("{}{}", if n < 0 { "-" } else { "" }, if v.len() <= 4 { v.iter().rev().fold(0u128, |a, w| a << 32 | *w as u128).to_string() } else { format!("0x{:x}{}", v.last().unwrap(), v.iter().rev().skip(1).map(|w| format!("{w:08x}")).collect::<String>()) })) }
            b'g' => P::Float(self.f64()?), b'y' => { let a = self.f64()?; P::Complex(a, self.f64()?) } b'f' => { let n = self.u8()? as usize; P::Float(String::from_utf8_lossy(self.n(n)?).parse().unwrap_or(0.0)) }
            b's' => { let n = self.u32()? as usize; P::Bytes(self.n(n)?.to_vec()) }
            b'u' | b't' | b'a' | b'A' => { let n = self.u32()? as usize; P::Str(String::from_utf8_lossy(self.n(n)?).into_owned()) } b'z' | b'Z' => { let n = self.u8()? as usize; P::Str(String::from_utf8_lossy(self.n(n)?).into_owned()) }
            b')' => { let n = self.u8()? as usize; self.seq('(', n)? } b'(' => { let n = self.u32()? as usize; self.seq('(', n)? } b'[' => { let n = self.u32()? as usize; self.seq('[', n)? } b'<' | b'>' => { let n = self.u32()? as usize; self.seq('{', n)? }
            b'{' => { loop { if self.d.get(self.p) == Some(&b'0') { self.p += 1; break } self.get()?; self.get()?; } P::Dict }
            b':' => { let a = self.get()?; let b = self.get()?; let c = self.get()?; P::Seq('(', vec![a, b, c]) }
            b'r' => { let i = self.u32()? as usize; self.refs.get(i).cloned().ok_or("this .pyc refers to something it does not hold")? }
            b'c' => {
                let mut c = Code { at, ..Code::default() };
                c.args = self.u32()?; if self.v >= 8 { self.u32()?; } self.u32()?; if self.v < 11 { self.u32()?; } self.u32()?; self.u32()?;
                if let P::Bytes(b) = self.get()? { c.code = b }
                if let P::Seq(_, v) = self.get()? { c.consts = v }
                c.names = self.get()?.strs(); c.locals = self.get()?.strs();
                if self.v >= 11 { self.get()?; } else { let f = self.get()?.strs(); let x = self.get()?.strs(); c.cells = [x, f].concat() }
                self.get()?; if let P::Str(s) = self.get()? { c.name = s }
                if self.v >= 11 && let P::Str(s) = self.get()? { c.name = s }
                c.first = self.u32()?; self.get()?; if self.v >= 11 { self.get()?; }
                P::Code(std::rc::Rc::new(c))
            }
            x => return Err(format!("this .pyc holds something unexpected ({:?})", x as char)),
        };
        if flag { self.refs[slot] = r.clone() }
        self.deep -= 1; Ok(r)
    }
}
const BIN: [&str; 27] = ["+", "&", "//", "<<", "@", "*", "%", "|", "**", ">>", "-", "/", "^", "+=", "&=", "//=", "<<=", "@=", "*=", "%=", "|=", "**=", ">>=", "-=", "/=", "^=", "[]"];
fn pyc(d: &[u8], v: u8) -> R<Program> {
    let mut m = M { d, p: if v >= 7 { 16 } else { 12 }, refs: vec![], v, deep: 0 };
    let P::Code(top) = m.get()? else { return Err("this .pyc holds no code".into()) };
    let ops: HashMap<u8, (char, &str)> = crate::pyops::PY.iter().find(|x| x.0 == v).map(|x| x.1.split(' ').filter_map(|w| { let i = w.find(|c: char| !c.is_ascii_digit())?; Some((w[..i].parse().ok()?, (w[i..].chars().next()?, &w[i + 1..]))) }).collect()).unwrap_or_default();
    let mut p = Program { kind: format!("Python 3.{v} bytecode"), detail: vec![], funcs: vec![] };
    fn walk(c: &Code, path: &str, v: u8, ops: &HashMap<u8, (char, &str)>, p: &mut Program) {
        let name = if path.is_empty() || v >= 11 { c.name.clone() } else { format!("{path}.{}", c.name) };
        let (mut text, mut calls, mut strings) = (vec![], vec![], vec![]);
        let mut jumps = vec![]; let (mut i, mut ext) = (0, 0usize); let mut raw = vec![];
        let caches = |i: usize| c.code[i + 2..].chunks(2).take_while(|x| x[0] == 0 && v >= 11).count();
        while i + 1 < c.code.len() {
            let (op, arg) = (c.code[i], ext << 8 | c.code[i + 1] as usize); let at = i; i += 2;
            let (k, n) = ops.get(&op).copied().unwrap_or(('-', "?"));
            if n == "EXTENDED_ARG" { ext = arg; continue } ext = 0; if n == "CACHE" { continue }
            let unit = if v >= 10 { 2 } else { 1 };
            let to = match k { 'j' => { let next = at + 2 + if v >= 12 { caches(at) * 2 } else if v == 11 { caches(at) * 2 } else { 0 }; Some(if n.contains("BACKWARD") { next.wrapping_sub(arg * unit) } else { next + arg * unit }) } 'J' => Some(arg * unit), _ => None };
            if let Some(t) = to { jumps.push(t) }
            raw.push((at, n, k, arg, to));
        }
        let mut last = String::new();
        for (at, n, k, arg, to) in raw {
            let local = |i: usize| c.locals.get(i).cloned().unwrap_or(format!("#{i}"));
            let s = match k {
                'c' => { let x = c.consts.get(arg); if let Some(P::Str(s)) = x && s.len() > 1 { note(&mut strings, s.clone()) } x.map_or(String::new(), P::show) }
                'n' => { let i = if n == "LOAD_GLOBAL" && v >= 11 || n == "LOAD_ATTR" && v >= 12 { arg >> 1 } else if n == "LOAD_SUPER_ATTR" { arg >> 2 } else { arg }; let s = c.names.get(i).cloned().unwrap_or(format!("#{i}")); last = if matches!(n, "LOAD_ATTR" | "LOAD_METHOD") && !last.is_empty() { format!("{last}.{s}") } else { s.clone() }; if n == "IMPORT_NAME" { note(&mut calls, format!("import {s}")) } s }
                'l' => { let s = local(arg); if n.starts_with("LOAD") { last = s.clone() } s } 'd' => format!("{}, {}", local(arg >> 4), local(arg & 15)),
                'f' => c.cells.get(arg).cloned().or(c.locals.get(arg).cloned()).unwrap_or(format!("#{arg}")),
                'k' => { let i = match v { 13.. => arg >> 5, 12 => arg >> 4, _ => arg }; ["<", "<=", "==", "!=", ">", ">=", "in", "not in", "is", "is not"].get(i).unwrap_or(&"?").to_string() }
                'j' | 'J' => format!("to {}", to.unwrap_or(0)),
                _ => if n == "BINARY_OP" { BIN.get(arg).unwrap_or(&"?").to_string() } else if n.contains("CALL") && n != "PRECALL" { if !last.is_empty() { note(&mut calls, last.clone()) } arg.to_string() } else if arg > 0 && !matches!(n, "RESUME" | "POP_TOP" | "RETURN_VALUE" | "NOP") { arg.to_string() } else { String::new() },
            };
            if n.starts_with("STORE") || n == "POP_TOP" { last.clear() }
            text.push(format!("{}{at:>5}  {:<28} {s}", if jumps.contains(&at) { "> " } else { "  " }, n.to_lowercase()).trim_end().to_string());
        }
        let args = c.locals.iter().take(c.args as usize).cloned().collect::<Vec<_>>().join(", ");
        p.funcs.push(CFn { name: if c.name == "<module>" { name.clone() } else { format!("{name}({args})") }, at: c.at as u64, size: c.code.len(), line: Some(c.first), text, calls, strings });
        for x in &c.consts { if let P::Code(x) = x { walk(x, if c.name == "<module>" { "" } else { &name }, v, ops, p) } }
    }
    walk(&top, "", v, &ops, &mut p);
    Ok(p)
}

// Java --------------------------------------------------------------------------------------------------
const JVM: &str = "nop aconst_null iconst_m1 iconst_0 iconst_1 iconst_2 iconst_3 iconst_4 iconst_5 lconst_0 lconst_1 fconst_0 fconst_1 fconst_2 dconst_0 dconst_1 bipush sipush ldc ldc_w ldc2_w iload lload fload dload aload iload_0 iload_1 iload_2 iload_3 lload_0 lload_1 lload_2 lload_3 fload_0 fload_1 fload_2 fload_3 dload_0 dload_1 dload_2 dload_3 aload_0 aload_1 aload_2 aload_3 iaload laload faload daload aaload baload caload saload istore lstore fstore dstore astore istore_0 istore_1 istore_2 istore_3 lstore_0 lstore_1 lstore_2 lstore_3 fstore_0 fstore_1 fstore_2 fstore_3 dstore_0 dstore_1 dstore_2 dstore_3 astore_0 astore_1 astore_2 astore_3 iastore lastore fastore dastore aastore bastore castore sastore pop pop2 dup dup_x1 dup_x2 dup2 dup2_x1 dup2_x2 swap iadd ladd fadd dadd isub lsub fsub dsub imul lmul fmul dmul idiv ldiv fdiv ddiv irem lrem frem drem ineg lneg fneg dneg ishl lshl ishr lshr iushr lushr iand land ior lor ixor lxor iinc i2l i2f i2d l2i l2f l2d f2i f2l f2d d2i d2l d2f i2b i2c i2s lcmp fcmpl fcmpg dcmpl dcmpg ifeq ifne iflt ifge ifgt ifle if_icmpeq if_icmpne if_icmplt if_icmpge if_icmpgt if_icmple if_acmpeq if_acmpne goto jsr ret tableswitch lookupswitch ireturn lreturn freturn dreturn areturn return getstatic putstatic getfield putfield invokevirtual invokespecial invokestatic invokeinterface invokedynamic new newarray anewarray arraylength athrow checkcast instanceof monitorenter monitorexit wide multianewarray ifnull ifnonnull goto_w jsr_w";
enum K { Utf(String), Num(String), Ref(u16), Pair(u16, u16), Kind(u8, u16), Skip }
struct J<'a> { d: &'a [u8], p: usize }
impl<'a> J<'a> {
    fn n(&mut self, n: usize) -> R<&'a [u8]> { let s = self.d.get(self.p..self.p.saturating_add(n)).ok_or("this class file ends too early")?; self.p += n; Ok(s) }
    fn u1(&mut self) -> R<u8> { Ok(self.n(1)?[0]) } fn u2(&mut self) -> R<u16> { let b = self.n(2)?; Ok(u16::from_be_bytes([b[0], b[1]])) } fn u4(&mut self) -> R<u32> { let b = self.n(4)?; Ok(u32::from_be_bytes(b.try_into().unwrap())) }
}
/// `(ILjava/lang/String;)V` as `void name(int, String)`.
fn jtype(s: &str) -> (Vec<String>, String) {
    fn one(b: &[u8], i: &mut usize) -> String { let mut dim = 0; while b.get(*i) == Some(&b'[') { dim += 1; *i += 1 } let c = b.get(*i).copied().unwrap_or(b'V'); *i += 1;
        let t = match c { b'B' => "byte".into(), b'C' => "char".into(), b'D' => "double".into(), b'F' => "float".into(), b'I' => "int".into(), b'J' => "long".into(), b'S' => "short".into(), b'Z' => "boolean".into(), b'V' => "void".into(), b'L' => { let s = *i; while *i < b.len() && b[*i] != b';' { *i += 1 } let t = String::from_utf8_lossy(&b[s..*i]).replace('/', "."); *i += 1; t.strip_prefix("java.lang.").filter(|x| !x.contains('.')).map(String::from).unwrap_or(t) } _ => "?".into() };
        t + &"[]".repeat(dim) }
    let b = s.as_bytes(); let mut i = 0; let mut a = vec![]; if b.first() == Some(&b'(') { i = 1; while i < b.len() && b[i] != b')' { a.push(one(b, &mut i)) } i += 1 } let r = one(b, &mut i); (a, r)
}
fn class(d: &[u8]) -> R<Program> {
    let mut j = J { d, p: 4 }; let minor = j.u2()?; let major = j.u2()?; let _ = minor;
    let n = j.u2()? as usize; let mut cp = vec![K::Skip]; while cp.len() < n {
        let t = j.u1()?; let (k, two) = match t {
            1 => { let l = j.u2()? as usize; (K::Utf(String::from_utf8_lossy(j.n(l)?).into_owned()), false) } 3 => (K::Num((j.u4()? as i32).to_string()), false), 4 => (K::Num(format!("{:?}f", f32::from_bits(j.u4()?))), false),
            5 => { let v = (j.u4()? as u64) << 32 | j.u4()? as u64; (K::Num(format!("{}L", v as i64)), true) } 6 => { let v = (j.u4()? as u64) << 32 | j.u4()? as u64; (K::Num(format!("{:?}", f64::from_bits(v))), true) }
            7 | 8 | 16 | 19 | 20 => (if t == 8 { K::Kind(8, j.u2()?) } else { K::Ref(j.u2()?) }, false), 9..=12 | 17 | 18 => (K::Pair(j.u2()?, j.u2()?), false), 15 => (K::Kind(j.u1()?, j.u2()?), false), x => return Err(format!("this class file has an unknown constant ({x})")) };
        cp.push(k); if two { cp.push(K::Skip) }
    }
    fn txt(cp: &[K], i: u16) -> String { deep(cp, i, 0) }
    fn deep(cp: &[K], i: u16, n: u8) -> String { let txt = |cp: &[K], i: u16| if n > 8 { String::new() } else { deep(cp, i, n + 1) }; match cp.get(i as usize) { Some(K::Utf(s)) => s.clone(), Some(K::Num(s)) => s.clone(), Some(K::Ref(r)) => { let t = txt(cp, *r); if t.starts_with('[') { jtype(&t).1 } else { t.replace('/', ".") } } Some(K::Kind(8, r)) => quote(&txt(cp, *r)), Some(K::Kind(_, r)) => txt(cp, *r), _ => String::new() } }
    /// class.name and type of a field or method.
    fn member(cp: &[K], i: u16) -> (String, String) { if let Some(K::Pair(c, nt)) = cp.get(i as usize) { let c = txt(cp, *c); if let Some(K::Pair(n, t)) = cp.get(*nt as usize) { return (if c.is_empty() { txt(cp, *n) } else { format!("{c}.{}", txt(cp, *n)) }, txt(cp, *t)) } } (String::new(), String::new()) }
    let flags = j.u2()?; let me = txt(&cp, j.u2()?); let sup = txt(&cp, j.u2()?); let ni = j.u2()?; let mut ifs = vec![]; for _ in 0..ni { let i = j.u2()?; ifs.push(txt(&cp, i)) }
    let mut p = Program { kind: format!("Java {} class", major.saturating_sub(44)), detail: vec![format!("{} {me}{}{}", if flags & 0x200 != 0 { "interface" } else if flags & 0x4000 != 0 { "enum" } else { "class" }, if sup.is_empty() || sup == "java.lang.Object" { String::new() } else { format!(" extends {sup}") }, if ifs.is_empty() { String::new() } else { format!(" implements {}", ifs.join(", ")) })], funcs: vec![] };
    let ops: Vec<&str> = JVM.split(' ').collect();
    for methods in [false, true] {
        for _ in 0..j.u2()? {
            let at = j.p; let fl = j.u2()?; let name = txt(&cp, j.u2()?); let ty = txt(&cp, j.u2()?); let (a, r) = jtype(&ty);
            let mods: String = [(1, "public "), (2, "private "), (4, "protected "), (8, "static "), (16, "final "), (0x100, "native "), (0x400, "abstract ")].iter().filter(|x| fl & x.0 != 0 && (methods || x.0 < 0x100)).map(|x| x.1).collect();
            let mut code: Option<&[u8]> = None;
            for _ in 0..j.u2()? { let an = txt(&cp, j.u2()?); let l = j.u4()? as usize; let b = j.n(l)?; if an == "Code" && b.len() > 8 { let l = u32::from_be_bytes(b[4..8].try_into().unwrap()) as usize; code = b.get(8..8 + l) } }
            if !methods { if p.detail.len() < 60 { p.detail.push(format!("  {mods}{r} {name}")) } continue }
            let (mut text, mut calls, mut strings) = (vec![], vec![], vec![]); let c = code.unwrap_or(&[]); let mut i = 0; let mut jumps = vec![]; let mut lines: Vec<(usize, String)> = vec![];
            let at2 = |i: usize| c.get(i..i + 2).map_or(0, |b| i16::from_be_bytes([b[0], b[1]])); let at4 = |i: usize| c.get(i..i + 4).map_or(0, |b| i32::from_be_bytes(b.try_into().unwrap()));
            while i < c.len() {
                let op = c[i]; let mut n = ops.get(op as usize).copied().unwrap_or("?").to_string(); let u8a = c.get(i + 1).copied().unwrap_or(0); let u2 = at2(i + 1) as u16;
                let mut jump = |t: i64| { let t = (i as i64 + t) as usize; jumps.push(t); format!("to {t}") };
                let (len, s) = match op {
                    16 => (2, (u8a as i8).to_string()), 17 => (3, at2(i + 1).to_string()), 18..=20 => { let k = if op == 18 { u8a as u16 } else { u2 }; let s = txt(&cp, k); if let Some(K::Kind(8, r)) = cp.get(k as usize) { note(&mut strings, txt(&cp, *r)) } (if op == 18 { 2 } else { 3 }, s) }
                    21..=25 | 54..=58 | 169 => (2, format!("v{u8a}")), 132 => (3, format!("v{u8a} by {}", c.get(i + 2).copied().unwrap_or(0) as i8)),
                    153..=168 | 198 | 199 => (3, jump(at2(i + 1) as i64)), 200 | 201 => (5, jump(at4(i + 1) as i64)),
                    170 | 171 => { let q = (i + 4) & !3; let mut s = String::new(); let d = jump(at4(q) as i64); let len = if op == 170 { let (lo, hi) = (at4(q + 4), at4(q + 8)); let n = (hi as i64 - lo as i64 + 1).clamp(0, 5000); for k in 0..n { let _ = write!(s, "{}: {}, ", lo as i64 + k, jump(at4(q + 12 + k as usize * 4) as i64)); } q + 12 + n as usize * 4 - i } else { let n = at4(q + 4).clamp(0, 5000) as usize; for k in 0..n { let _ = write!(s, "{}: {}, ", at4(q + 8 + k * 8), jump(at4(q + 12 + k * 8) as i64)); } q + 8 + n * 8 - i }; (len, format!("{s}else {d}")) }
                    178..=181 => { let (m, t) = member(&cp, u2); (3, format!("{} {m}", jtype(&t).1)) }
                    182..=186 => { let (m, t) = member(&cp, u2); let m = if op == 186 { format!("dynamic {m}") } else { m }; let (a, r) = jtype(&t); note(&mut calls, m.clone()); (if op >= 185 { 5 } else { 3 }, format!("{r} {m}({})", a.join(", "))) }
                    187 | 189 | 192 | 193 => (3, txt(&cp, u2)), 188 => (2, ["boolean", "char", "float", "double", "byte", "short", "int", "long"].get(u8a.wrapping_sub(4) as usize).unwrap_or(&"?").to_string()), 197 => (4, txt(&cp, u2)),
                    196 => { n = format!("wide {}", ops.get(u8a as usize).unwrap_or(&"?")); if u8a == 132 { (6, format!("v{} by {}", at2(i + 2) as u16, at2(i + 4))) } else { (4, format!("v{}", at2(i + 2) as u16)) } }
                    _ => (1, String::new()),
                };
                lines.push((i, format!("{i:>5}  {n:<17}{s}").trim_end().to_string())); i += len;
            }
            for (at, l) in lines { text.push(format!("{}{l}", if jumps.contains(&at) { "> " } else { "  " })) }
            if c.is_empty() { text.push("  (no code here)".into()) }
            p.funcs.push(CFn { name: format!("{mods}{}({})", if name == "<init>" { format!("{me}.new") } else { format!("{r} {me}.{name}") }, a.join(", ")), at: at as u64, size: c.len(), line: None, text, calls, strings });
        }
    }
    Ok(p)
}

// WebAssembly -------------------------------------------------------------------------------------------
const NUM: &str = "i32.eqz i32.eq i32.ne i32.lt_s i32.lt_u i32.gt_s i32.gt_u i32.le_s i32.le_u i32.ge_s i32.ge_u i64.eqz i64.eq i64.ne i64.lt_s i64.lt_u i64.gt_s i64.gt_u i64.le_s i64.le_u i64.ge_s i64.ge_u f32.eq f32.ne f32.lt f32.gt f32.le f32.ge f64.eq f64.ne f64.lt f64.gt f64.le f64.ge i32.clz i32.ctz i32.popcnt i32.add i32.sub i32.mul i32.div_s i32.div_u i32.rem_s i32.rem_u i32.and i32.or i32.xor i32.shl i32.shr_s i32.shr_u i32.rotl i32.rotr i64.clz i64.ctz i64.popcnt i64.add i64.sub i64.mul i64.div_s i64.div_u i64.rem_s i64.rem_u i64.and i64.or i64.xor i64.shl i64.shr_s i64.shr_u i64.rotl i64.rotr f32.abs f32.neg f32.ceil f32.floor f32.trunc f32.nearest f32.sqrt f32.add f32.sub f32.mul f32.div f32.min f32.max f32.copysign f64.abs f64.neg f64.ceil f64.floor f64.trunc f64.nearest f64.sqrt f64.add f64.sub f64.mul f64.div f64.min f64.max f64.copysign i32.wrap_i64 i32.trunc_f32_s i32.trunc_f32_u i32.trunc_f64_s i32.trunc_f64_u i64.extend_i32_s i64.extend_i32_u i64.trunc_f32_s i64.trunc_f32_u i64.trunc_f64_s i64.trunc_f64_u f32.convert_i32_s f32.convert_i32_u f32.convert_i64_s f32.convert_i64_u f32.demote_f64 f64.convert_i32_s f64.convert_i32_u f64.convert_i64_s f64.convert_i64_u f64.promote_f32 i32.reinterpret_f32 i64.reinterpret_f64 f32.reinterpret_i32 f64.reinterpret_i64 i32.extend8_s i32.extend16_s i64.extend8_s i64.extend16_s i64.extend32_s";
const MEM: &str = "i32.load i64.load f32.load f64.load i32.load8_s i32.load8_u i32.load16_s i32.load16_u i64.load8_s i64.load8_u i64.load16_s i64.load16_u i64.load32_s i64.load32_u i32.store i64.store f32.store f64.store i32.store8 i32.store16 i64.store8 i64.store16 i64.store32";
struct W<'a> { d: &'a [u8], p: usize }
impl<'a> W<'a> {
    fn b(&mut self) -> R<u8> { let b = *self.d.get(self.p).ok_or("this module ends too early")?; self.p += 1; Ok(b) }
    fn u(&mut self) -> R<u64> { let (mut r, mut s) = (0u64, 0); loop { let b = self.b()?; if s < 64 { r |= (b as u64 & 127) << s } s += 7; if b & 128 == 0 { return Ok(r) } if s > 70 { return Err("this module is damaged".into()) } } }
    fn s(&mut self) -> R<i64> { let (mut r, mut s) = (0i64, 0); loop { let b = self.b()?; if s < 64 { r |= (b as i64 & 127) << s } s += 7; if b & 128 == 0 { if s < 64 && b & 64 != 0 { r |= -1 << s } return Ok(r) } if s > 70 { return Err("this module is damaged".into()) } } }
    fn n(&mut self, n: usize) -> R<&'a [u8]> { let s = self.d.get(self.p..self.p.saturating_add(n)).ok_or("this module ends too early")?; self.p += n; Ok(s) }
    fn name(&mut self) -> R<String> { let n = self.u()? as usize; Ok(String::from_utf8_lossy(self.n(n)?).into_owned()) }
}
fn wty(b: u8) -> &'static str { match b { 0x7f => "i32", 0x7e => "i64", 0x7d => "f32", 0x7c => "f64", 0x7b => "v128", 0x70 => "funcref", 0x6f => "externref", _ => "?" } }
fn wasm(d: &[u8]) -> R<Program> {
    let mut w = W { d, p: 8 }; let mut p = Program { kind: "WebAssembly module".into(), detail: vec![], funcs: vec![] };
    let mut types: Vec<String> = vec![]; let mut fty: Vec<usize> = vec![]; let mut names: HashMap<u64, String> = HashMap::default(); let mut imports = 0u64; let mut code: Option<(usize, usize)> = None; let mut data: Vec<(i64, &[u8])> = vec![]; let mut made = vec![];
    while w.p < d.len() {
        let id = w.b()?; let n = w.u()? as usize; let end = w.p.saturating_add(n); if end > d.len() { return Err("this module ends too early".into()) } let start = w.p;
        match id {
            0 => { let k = w.name()?; match k.as_str() {
                "name" => while w.p < end { let sub = w.b()?; let l = w.u()? as usize; let e = w.p + l; if sub == 1 { for _ in 0..w.u()? { let i = w.u()?; let s = w.name()?; names.insert(i, s); } } w.p = e }
                "producers" => for _ in 0..w.u()? { w.name()?; for _ in 0..w.u()? { let a = w.name()?; let b = w.name()?; made.push(format!("{a} {b}").trim().to_string()) } }
                _ => p.detail.push(format!("custom section {k} ({} bytes)", end.saturating_sub(w.p))) } }
            1 => for _ in 0..w.u()? { if w.b()? != 0x60 { break } let a: Vec<&str> = { let n = w.u()? as usize; w.n(n)?.iter().map(|b| wty(*b)).collect() }; let r: Vec<&str> = { let n = w.u()? as usize; w.n(n)?.iter().map(|b| wty(*b)).collect() }; types.push(format!("({}){}", a.join(", "), if r.is_empty() { String::new() } else { format!(" -> {}", r.join(", ")) })) },
            2 => for _ in 0..w.u()? { let (m, f) = (w.name()?, w.name()?); match w.b()? { 0 => { let t = w.u()? as usize; names.entry(imports).or_insert(format!("{m}.{f}")); fty.push(t); imports += 1; p.detail.push(format!("imports function {m}.{f}{}", types.get(t).cloned().unwrap_or_default())) } 1 => { w.b()?; let l = w.b()?; w.u()?; if l & 1 != 0 { w.u()?; } } 2 => { let l = w.b()?; let a = w.u()?; if l & 1 != 0 { w.u()?; } p.detail.push(format!("imports memory {m}.{f} ({a} pages)")) } 3 => { w.b()?; w.b()?; } _ => break } },
            3 => for _ in 0..w.u()? { fty.push(w.u()? as usize) },
            5 => for _ in 0..w.u()? { let l = w.b()?; let a = w.u()?; let b = if l & 1 != 0 { Some(w.u()?) } else { None }; p.detail.push(format!("memory: {} KB to start{}", a * 64, b.map_or(String::new(), |b| format!(", at most {} KB", b * 64)))) },
            7 => for _ in 0..w.u()? { let s = w.name()?; let k = w.b()?; let i = w.u()?; if k == 0 { names.entry(i).or_insert(s.clone()); p.detail.push(format!("exports function {s}")) } },
            10 => code = Some((w.p, end)),
            11 => for _ in 0..w.u()? { let f = w.u()?; let mut at = -1; if f == 2 { w.u()?; } if f != 1 { let op = w.b()?; if op == 0x41 || op == 0x42 { at = w.s()? } else if op == 0x23 { w.u()?; } while w.b()? != 0x0b {} } let n = w.u()? as usize; data.push((at, w.n(n)?)) },
            _ => {}
        }
        let _ = start; w.p = end;
    }
    if !made.is_empty() { p.detail.insert(0, format!("made with {}", made.join(", "))) }
    let text_at = |a: i64| -> Option<String> { data.iter().find(|(s, b)| *s >= 0 && a >= *s && a < *s + b.len() as i64).and_then(|(s, b)| { let b = &b[(a - s) as usize..]; let n = b.iter().position(|c| *c == 0)?; let t = std::str::from_utf8(&b[..n]).ok()?; (n > 3 && t.chars().all(|c| !c.is_control() || c == '\n' || c == '\t')).then(|| t.to_string()) }) };
    let fname = |i: u64| names.get(&i).cloned().unwrap_or(format!("func_{i}"));
    let (num, mem): (Vec<&str>, Vec<&str>) = (NUM.split(' ').collect(), MEM.split(' ').collect());
    if let Some((a, _)) = code { w.p = a; let n = w.u()?; for k in 0..n {
        let size = w.u()? as usize; let at = w.p; let end = at + size; let me = imports + k;
        let mut text = vec![]; let (mut calls, mut strings) = (vec![], vec![]); let mut depth = 1usize;
        for _ in 0..w.u()? { let c = w.u()?; let t = w.b()?; text.push(format!("  local {c} x {}", wty(t))) }
        while w.p < end {
            let pc = w.p; let op = w.b()?; let mut s = String::new(); let n: String; let mut pad = depth;
            let block = |w: &mut W, types: &[String]| -> R<String> { let b = *w.d.get(w.p).unwrap_or(&0x40); if b == 0x40 { w.p += 1; Ok(String::new()) } else if b >= 0x6f && b < 0x80 { w.p += 1; Ok(format!("-> {}", wty(b))) } else { let t = w.s()? as usize; Ok(types.get(t).cloned().unwrap_or_default()) } };
            match op {
                0 => n = "unreachable".into(), 1 => n = "nop".into(), 2 | 3 | 4 => { n = ["block", "loop", "if"][op as usize - 2].into(); s = block(&mut w, &types)?; depth += 1 } 5 => { n = "else".into(); pad = depth.saturating_sub(1) } 0x0b => { depth = depth.saturating_sub(1); pad = depth; n = "end".into(); if depth == 0 { break } }
                0x0c | 0x0d => { n = if op == 12 { "br" } else { "br_if" }.into(); s = w.u()?.to_string() } 0x0e => { n = "br_table".into(); let c = w.u()?; let mut v = vec![]; for _ in 0..=c.min(100_000) { v.push(w.u()?.to_string()) } s = v.join(" ") } 0x0f => n = "return".into(),
                0x10 | 0x12 => { let i = w.u()?; let f = fname(i); note(&mut calls, f.clone()); n = if op == 16 { "call" } else { "return_call" }.into(); s = f + &fty.get(i as usize).and_then(|t| types.get(*t)).cloned().unwrap_or_default() }
                0x11 | 0x13 => { let t = w.u()? as usize; w.u()?; n = "call_indirect".into(); s = types.get(t).cloned().unwrap_or_default() } 0x1a => n = "drop".into(), 0x1b => n = "select".into(), 0x1c => { n = "select".into(); let c = w.u()? as usize; w.n(c)?; }
                0x20..=0x24 => { n = ["local.get", "local.set", "local.tee", "global.get", "global.set"][op as usize - 0x20].into(); s = w.u()?.to_string() } 0x25 | 0x26 => { n = if op == 0x25 { "table.get" } else { "table.set" }.into(); s = w.u()?.to_string() }
                0x28..=0x3e => { n = mem[op as usize - 0x28].into(); w.u()?; let o = w.u()?; if o > 0 { s = format!("+{o}") } if let Some(t) = text_at(o as i64).filter(|_| o > 255) { let _ = write!(s, "  ; {}", quote(&t)); } }
                0x3f | 0x40 => { w.b()?; n = if op == 0x3f { "memory.size" } else { "memory.grow" }.into() }
                0x41 | 0x42 => { let v = w.s()?; n = if op == 0x41 { "i32.const" } else { "i64.const" }.into(); s = v.to_string(); if let Some(t) = text_at(v).filter(|_| v > 255) { let _ = write!(s, "  ; {}", quote(&t)); note(&mut strings, t) } }
                0x43 => { n = "f32.const".into(); s = format!("{:?}", f32::from_le_bytes(w.n(4)?.try_into().unwrap())) } 0x44 => { n = "f64.const".into(); s = format!("{:?}", f64::from_le_bytes(w.n(8)?.try_into().unwrap())) }
                0x45..=0xc4 => n = num[op as usize - 0x45].into(), 0xd0 => { n = "ref.null".into(); w.b()?; } 0xd1 => n = "ref.is_null".into(), 0xd2 => { n = "ref.func".into(); s = fname(w.u()?) }
                0xfc => { let x = w.u()?; n = ["i32.trunc_sat_f32_s", "i32.trunc_sat_f32_u", "i32.trunc_sat_f64_s", "i32.trunc_sat_f64_u", "i64.trunc_sat_f32_s", "i64.trunc_sat_f32_u", "i64.trunc_sat_f64_s", "i64.trunc_sat_f64_u", "memory.init", "data.drop", "memory.copy", "memory.fill", "table.init", "elem.drop", "table.copy", "table.grow", "table.size", "table.fill"].get(x as usize).unwrap_or(&"?").to_string(); match x { 8 | 12 | 14 => { w.u()?; w.u()?; } 9 | 11 | 13 | 15 | 16 | 17 => { w.u()?; } 10 => { w.u()?; w.u()?; } _ => {} } }
                0xfd => { let x = w.u()?; n = format!("simd.{x:#x}"); match x { 0..=11 | 92 | 93 => { w.u()?; w.u()?; } 12 | 13 => { w.n(16)?; } 21..=34 => { w.b()?; } 84..=91 => { w.u()?; w.u()?; w.b()?; } _ => {} } }
                0xfe => { let x = w.u()?; n = format!("atomic.{x:#x}"); if x == 3 { w.b()?; } else { w.u()?; w.u()?; } }
                x => { n = format!("unknown instruction {x:#x}"); w.p = end }
            }
            text.push(format!("  {pc:>6x}  {}{n:<14} {s}", "  ".repeat(pad.saturating_sub(1).min(40))).trim_end().to_string());
        }
        p.funcs.push(CFn { name: fname(me) + &fty.get(me as usize).and_then(|t| types.get(*t)).cloned().unwrap_or_default(), at: at as u64, size, line: None, text, calls, strings }); w.p = end;
    } }
    for (at, b) in &data { if p.detail.len() < 400 { p.detail.push(format!("data: {} bytes{}", b.len(), if *at >= 0 { format!(" at {at}") } else { String::new() })) } }
    Ok(p)
}

// Questions ---------------------------------------------------------------------------------------------
impl CFn {
    fn head(&self) -> String { format!("{:#x} {} ({} bytes{})", self.at, self.name, self.size, self.line.map_or(String::new(), |l| format!(", line {l}"))) }
    /// The name without its types.
    pub fn short(&self) -> &str { let s = self.name.split('(').next().unwrap_or(""); s.rsplit(' ').next().unwrap_or(s) }
}
impl Program {
    pub fn report(&self, path: &str, limit: usize) -> String {
        let mut o = format!("{}  {}, {} functions\n", path.rsplit('/').next().unwrap_or(path), self.kind, self.funcs.len());
        for l in self.detail.iter().take(limit.max(30)) { let _ = writeln!(o, "{l}"); } if self.detail.len() > limit.max(30) { let _ = writeln!(o, "… {} more lines", self.detail.len() - limit.max(30)); }
        let mut c: HashMap<&str, usize> = HashMap::default(); for f in &self.funcs { for x in &f.calls { *c.entry(x).or_default() += 1 } }
        let own: crate::fast::HashSet<&str> = self.funcs.iter().map(|f| f.short()).collect(); let mut c: Vec<_> = c.into_iter().filter(|x| !own.contains(x.0)).collect(); c.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        if !c.is_empty() { let _ = writeln!(o, "\nUses most from outside:"); for (n, k) in c.iter().take(limit) { let _ = writeln!(o, "  {n} ({k} function{})", if *k == 1 { "" } else { "s" }); } }
        let mut big: Vec<&CFn> = self.funcs.iter().collect(); big.sort_by_key(|f| std::cmp::Reverse(f.size)); let _ = writeln!(o, "\nLargest functions:"); for f in big.iter().take(limit) { let _ = writeln!(o, "  {}", f.head()); }
        o
    }
    pub fn get(&self, who: &str) -> R<&CFn> {
        if let Some(a) = who.strip_prefix("0x").and_then(|x| u64::from_str_radix(x, 16).ok()) { return self.funcs.iter().find(|f| f.at == a).or_else(|| self.funcs.iter().find(|f| a > f.at && a < f.at + f.size as u64)).ok_or(format!("no function at {who}")) }
        let v: Vec<&CFn> = self.funcs.iter().filter(|f| f.name == who || f.short() == who || f.short().rsplit(['.', '$']).next() == Some(who)).collect();
        match v[..] { [f] => Ok(f), [] => Err(format!("no function named {who}")), _ => if let Some(f) = v.iter().find(|f| f.name == who || f.short() == who) { Ok(f) } else { Err(format!("{who} could be any of:\n{}", v.iter().map(|f| f.head()).collect::<Vec<_>>().join("\n"))) } }
    }
    pub fn show(&self, who: &str, limit: usize) -> R<String> { let f = self.get(who)?; let mut o = f.head() + "\n"; for l in f.text.iter().take(limit) { let _ = writeln!(o, "{l}"); } if f.text.len() > limit { let _ = writeln!(o, "… {} more lines (use --limit)", f.text.len() - limit); } Ok(o) }
    pub fn find(&self, t: &str, limit: usize) -> (String, usize) {
        let mut m: Vec<(&str, Vec<&CFn>)> = vec![]; for f in &self.funcs { for s in &f.strings { if s.contains(t) { match m.iter_mut().find(|x| x.0 == s) { Some(x) => x.1.push(f), None => m.push((s, vec![f])) } } } }
        let mut o = format!("{} string{}\n", m.len(), if m.len() == 1 { "" } else { "s" }); for (s, f) in m.iter().take(limit) { let _ = writeln!(o, "{}", quote(s)); for f in f.iter().take(8) { let _ = writeln!(o, "    {}", f.head()); } } (o, m.len())
    }
    pub fn callers(&self, who: &str, limit: usize) -> (String, usize) {
        let w = self.get(who).map(|f| f.short().to_string()).unwrap_or(who.into()); let hit = |c: &str| c == w || c == who || c.rsplit('.').next() == Some(who) || c.rsplit('.').next() == w.rsplit('.').next() && !w.contains('.');
        let v: Vec<&CFn> = self.funcs.iter().filter(|f| f.calls.iter().any(|c| hit(c))).collect(); let mut o = format!("{} function{} call {who}\n", v.len(), if v.len() == 1 { "" } else { "s" }); for f in v.iter().take(limit) { let _ = writeln!(o, "  {}", f.head()); } (o, v.len())
    }
}
