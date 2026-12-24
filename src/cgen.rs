//! Decompiler, last part: values become variables with types, blocks become if, while and switch, and
//! the result is printed as C that compiles.
use crate::{dec::{self, D, Dec, End, Ret, SP0, Tgt}, elf::Elf, facts, ir::*, tidy::simp};
use std::{collections::{BTreeMap, BTreeSet}, fmt::Write};
use crate::fast::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kd { Int, Bool, Fl, /** Pointer to elements of so many bytes. */ Ptr(u8) }
/// `s`: signed. `sx`: the full 64-bit value is the sign-extension of this one, rather than having zeros above.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Ty { w: u8, s: bool, sx: bool, k: Kd }
const fn int(w: u8, s: bool) -> Ty { Ty { w, s, sx: false, k: Kd::Int } }
/// Bytes in an element; codes past 64 mean floats.
fn esz(n: u8) -> u8 { n & 15 }
fn ename(n: u8) -> String { match n { 68 => "float".into(), 72 => "double".into(), n => format!("uint{}_t", n as u32 * 8) } }
fn tyname(t: Ty) -> String { match t.k { Kd::Fl => if t.w == 4 { "float".into() } else { "double".into() }, Kd::Ptr(n) => format!("{} *", ename(n)), Kd::Bool => "int".into(), Kd::Int => format!("{}int{}_t", if t.s { "" } else { "u" }, t.w as u32 * 8) } }
#[derive(Clone, Debug)]
struct Var { name: String, ty: Ty, defw: u8, usew: u8, fl: i32, flw: u8, sg: i32, ptr: i32, acc: BTreeSet<u8>, odd: bool, param: bool, steps: bool, hint: Option<&'static str>, defs: usize, whole: bool }
#[derive(Clone, Debug, PartialEq)]
enum N { S(D), /** The same, and the place to declare its variable. */ Dl(D), If(E, Vec<N>, Vec<N>), Loop(Option<E>, Vec<N>), Do(Vec<N>, E), For(Option<Box<D>>, E, Box<D>, Vec<N>), Switch(E, Vec<(Vec<u64>, Vec<N>)>), Goto(usize), Label(usize), Break, Continue, Ret(Option<E>), Stop, Lost(E) }
#[derive(Clone, Copy)]
enum Cx { Loop(usize, Option<usize>), Switch(Option<usize>) }
#[derive(Clone, Debug, Default)]
struct Obj { name: String, size: u64, span: u64, open: bool, acc: BTreeSet<(i64, u8)>, indexed: bool, taken: bool, float: bool, write: bool, /** Made of pieces that overlap. */ joined: bool }
#[allow(dead_code)]
pub struct Out { name: String, headers: BTreeSet<&'static str>, helpers: Vec<String>, decls: Vec<String>, body: String, pub code: String, /** Things that could not be translated. */ pub gaps: Vec<String>, /** Functions of the same file it calls. */ pub calls: Vec<u64>, pub ret: u8, pub proto: dec::Proto }

struct Gen<'a> {
    /** Addresses the code never names, only reaches from a table: the table, and how far from its start. */ beside: BTreeMap<u64, (u64, i64)>,
    /** Those that mark the end of their table. */ ends: BTreeSet<u64>,
    /** Where every symbol is, in order. */ marks: Vec<u64>,
    vals: HashMap<Reg, Vec<E>>, tests: Vec<E>, /** Define the data it uses instead of naming it. */ own: bool,
    d: Dec<'a>, e: &'a Elf, z: u8, v: HashMap<Reg, Var>, objs: BTreeMap<u64, Obj>, refs: BTreeSet<u64>, helpers: BTreeSet<String>, calls: BTreeSet<u64>, syms: std::sync::Arc<crate::elf::Names>, labels: BTreeSet<usize>,
    loops: HashMap<usize, HashSet<usize>>, inner: HashMap<usize, Vec<usize>>, after: HashMap<usize, Vec<usize>>, special: HashSet<usize>, done: HashSet<usize>, rpo: Vec<usize>, headers: BTreeSet<&'static str>, image: bool, retty: Ty, bodies: BTreeMap<String, String>, fordecl: HashSet<Reg>, sigs: HashMap<u64, Sig>, /** Functions called but not printed here. */ outer: HashMap<u64, Sig>,
}
/// The C type of a function: result, then parameters, the whole-number ones first.
#[derive(Clone, Debug)]
pub struct Sig { ret: Ty, args: Vec<Ty>, ints: usize, more: bool, mix: u8 }
/// Arguments are kept as whole numbers followed by floats. Put them in the order the function was written with, where that is known.
fn spread<T>(v: Vec<T>, ints: usize, mix: u8) -> Vec<T> {
    if mix == 0 { return v }
    let mut b = v.into_iter(); let a: Vec<T> = b.by_ref().take(ints).collect(); let mut a = a.into_iter(); let mut o = vec![]; let mut p = 0;
    loop { let x = if p < 8 && mix >> p & 1 != 0 { b.next().or_else(|| a.next()) } else { a.next().or_else(|| b.next()) }; match x { Some(x) => o.push(x), None => return o } p += 1 }
}
impl Sig { fn text(&self, name: &str, names: Option<&[String]>) -> String { let ret = if self.ret.w == 0 { "void".to_string() } else { tyname(self.ret) }; let sp = |t: &str| if t.ends_with('*') { "" } else { " " }; let v: Vec<String> = self.args.iter().enumerate().map(|(i, t)| { let t = tyname(*t); match names { Some(n) => format!("{t}{}{}", sp(&t), n[i]), None => t } }).collect(); let v = spread(v, self.ints, self.mix); format!("{ret}{}{name}({})", sp(&ret), if v.is_empty() { "void".into() } else { v.join(", ") + if self.more { ", ..." } else { "" } }) } }
/// Print function `d` as C. `image`: refer to the program's data through a loaded copy, for running it.
fn open(mut d: Dec, image: bool) -> Gen {
    d.verify("start");
    joins(&mut d);
    d.verify("joins");
    let map = merge(&mut d);
    d.verify("merge");
    let e = d.e; let z = d.ptr();
    let (syms, marks) = e.names.get_or_init(|| {
        let mut syms: HashMap<u64, (String, u64)> = HashMap::default();
        e.symbols(|n, v, def| if def && v != 0 { let n = String::from_utf8_lossy(n).into_owned(); syms.entry(v).or_insert((n, 0)); });
        // Names a compiler makes up for text say less than the text.
        syms.retain(|_, x| !(x.0.starts_with("__str") && x.0[5..].bytes().all(|c| c.is_ascii_digit() || matches!(c, b'.' | b'_'))));
        // A function of its own that has a C library name would clash with the library's.
        for (v, x) in &mut syms { let n = clean(&x.0); if (header(&n).is_some() || dec::libc_text(&n).is_some()) && e.is_code(if e.arch == crate::elf::Arch::Arm { *v & !1 } else { *v }) && d.stub_name(*v).is_none() { x.0 = format!("own_{n}") } }
        e.sizes(|v, s| if let Some(x) = syms.get_mut(&v) { x.1 = x.1.max(s) });
        let mut marks: Vec<u64> = syms.keys().copied().collect(); marks.sort_unstable(); (std::sync::Arc::new(syms), marks)
    }).clone();
    let mut refs = BTreeSet::new();
    crate::isa::each(e, d.f, |i| for (t, k) in i.refs() { if *k == crate::scan::Kind::Addr { refs.insert(*t);
        // An address kept in a table for the loader counts as well.
        if let Ok(i) = e.fixups().binary_search_by_key(t, |x| x.0) && let crate::elf::Fix::Ptr(p) | crate::elf::Fix::Pick(p) = &e.fixups()[i].1 { refs.insert(*p); } } });
    let params: Vec<(Reg, bool)> = d.params.iter().map(|p| (map.get(&p.0).copied().unwrap_or(p.0), p.1)).collect();
    d.params = params;
    // A place just past or before a table, folded into one number: say it in terms of the table.
    let mut beside: BTreeMap<u64, (u64, i64)> = BTreeMap::new(); let mut ends: BTreeSet<u64> = BTreeSet::new(); {
        let odd = |v: u64| v > 0xfff && !refs.contains(&v) && !syms.contains_key(&v) && e.mapped(v) && e.sections_hold(v.wrapping_sub(1)) && !e.is_code(v) && !e.is_code(v - 1);
        let table = |r: &u64| *r > 0xfff && e.sections_hold(*r) && !e.is_code(*r) && !e.in_got(*r);
        let mut from: HashMap<Reg, Vec<E>> = HashMap::default(); for b in &d.b { for x in &b.d { if let D::Let(v, x) = x { from.entry(*v).or_default().push(x.clone()); } } for (v, a) in &b.phi { from.entry(*v).or_default().extend(a.iter().map(|x| x.1.clone())); } }
        let start = |x: &E| -> Vec<u64> { let mut o = vec![]; let mut work = vec![x.clone()]; let mut seen = HashSet::default(); while let Some(x) = work.pop() { match &x { E::K(k) if refs.contains(k) && table(k) => o.push(*k), E::R(q) if seen.insert(*q) && seen.len() < 40 => work.extend(from.get(q).into_iter().flatten().cloned()), E::Bi(B::Add, w, a, b) if *w == z => { work.push((**a).clone()); work.push((**b).clone()) } E::Bi(B::Sub, w, a, _) if *w == z => work.push((**a).clone()), _ => {} } } o };
        let mut met: Vec<(u64, u64)> = vec![];
        // Where the end of a table is where something else begins, count from the table.
        for b in &mut d.b { let mut fix = |x: &mut E| dec::swap(x, &mut |x| if let E::Bi(o, w, a, k) = x && o.test() && !o.float() && *w == z && let E::K(v) = **k && v > 0xfff && !refs.contains(&v) && syms.contains_key(&v) && !e.is_code(v) && e.mapped(v) && let Some(r) = start(a).into_iter().find(|r| *r < v && syms.get(r).is_none_or(|s| s.1 == 0 || s.1 == v - r)) { Some(E::Bi(*o, *w, Box::new(bi(B::Add, z, (**a).clone(), E::K(r.wrapping_sub(v) & mask(z)))), Box::new(E::K(r)))) } else { None }); for x in &mut b.d { dec::each_d(x, &mut fix) } dec::each_end(&mut b.end, &mut fix); }
        let mut found = vec![]; let mut look = |x: &E| {
            // Two addresses that are compared lie in the same table.
            if let E::Bi(o, w, a, b) = x && o.test() && *w == z && !matches!(**b, E::K(_)) { let (p, q) = (start(a), start(b)); if !p.is_empty() && !q.is_empty() { for v in &q { if !p.contains(v) && let Some(r) = p.iter().min_by_key(|r| r.abs_diff(*v)) && !q.contains(r) && r.abs_diff(*v) < 1 << 16 { let (lo, hi) = (*r.min(v), *r.max(v)); if !syms.contains_key(&hi) { met.push((hi, lo)) } } } } }
            if !x.has(&|p| matches!(p, E::K(v) if odd(*v))) { return } let mut all = vec![x.clone()]; while let Some(x) = all.pop() { x.parts(&mut |p| all.push(p.clone())); match &x {
            E::Ld(a, _) => if let E::Bi(B::Add, w, _, k) = &**a && *w == z && let E::K(v) = **k && odd(v) { found.push((v, None)) },
            E::Bi(o, w, a, k) if o.test() && *w == z && let E::K(v) = **k && odd(v) => for r in start(a) { if r < v && v - r < 1 << 20 { found.push((v, Some(r))); ends.insert(v); break } },
            _ => {} } } };
        for b in &mut d.b { for x in &mut b.d { if let D::St(E::Bi(B::Add, w, _, k), ..) = x && *w == z && let E::K(v) = **k && odd(v) { look(&E::Ld(Box::new(bi(B::Add, z, E::R(SP0), E::K(v))), 1)); } dec::each_d(x, &mut |e| look(e)) } dec::each_end(&mut b.end, &mut |e| look(e)); }
        for (v, r) in found { let r = r.or_else(|| { let lo = refs.range(v.saturating_sub(256)..v).rev().find(|r| table(r)); let hi = refs.range(v..v + 256).find(|r| table(r)); match (lo, hi) { (Some(a), Some(b)) => Some(if v - a <= b - v { *a } else { *b }), (a, b) => a.or(b).copied() } }); if let Some(r) = r { beside.insert(v, (r, v as i64 - r as i64)); } }
        for (hi, lo) in met { beside.entry(hi).or_insert((lo, hi as i64 - lo as i64)); }
        settle(&mut beside);
    }
    for v in beside.keys() { refs.insert(*v); }
    let mut g = Gen { e, z, v: HashMap::default(), objs: BTreeMap::new(), refs, helpers: BTreeSet::new(), calls: BTreeSet::new(), syms, labels: BTreeSet::new(), loops: HashMap::default(), inner: HashMap::default(), after: HashMap::default(), special: HashSet::default(), done: HashSet::default(), rpo: vec![], headers: BTreeSet::new(), image, retty: int(z, false), bodies: BTreeMap::new(), fordecl: HashSet::default(), sigs: HashMap::default(), outer: HashMap::default(), vals: HashMap::default(), tests: vec![], own: false, beside: beside.clone(), ends, marks, d };
    for (r, _) in beside.values() { g.object(*r, None, false, false); }
    g.types();
    g.cluster();
    g.sign();
    g
}
/// Print one function as C. `image`: refer to the program's data through a loaded copy, for running it.
pub fn print(d: Dec, image: bool) -> Out { let mut g = open(d, image); let body = g.shape(); g.write(body) }
thread_local! { pub static PAD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
/// How many elements a table gets in front of it in a check, where random inputs may also read before its start.
fn front(n: &str, p: u64) -> String { if p == 0 { format!("{n}_") } else { format!("({n}_ + {p})") } }
fn ahead(bytes: u64, fixed: bool) -> u64 { if PAD.with(|p| p.get()) && fixed && bytes <= 8192 { 256 } else { 0 } }
fn padded(bytes: u64, n: u8, fixed: bool) -> u64 { if PAD.with(|p| p.get()) && fixed && bytes <= 8192 { bytes + 256 * n as u64 } else { bytes } }
/// Print several functions as one piece of C that stands on its own. The first is the one asked for.
/// Tables name functions without saying what they take; where that is known from a call, the full declaration stands alone.
fn once(s: String) -> String {
    if !s.contains("();\n") { return s }
    let name = |l: &str| -> Option<String> { let l = l.strip_prefix("extern ")?; let i = l.find('(')?; l[..i].rsplit([' ', '*']).next().map(|x| x.to_string()) };
    let full: HashSet<String> = s.lines().filter(|l| !l.ends_with("();")).filter_map(name).collect(); let mut seen = HashSet::default();
    s.lines().filter(|l| if l.ends_with("();") && let Some(n) = name(l) { !full.contains(&n) && seen.insert(n) } else { true }).fold(String::with_capacity(s.len()), |o, l| o + l + "\n")
}
pub fn print_all(v: Vec<Dec>) -> (String, Vec<String>, Shape) {
    // Where two readings still disagree, the function's own counts: nothing comes back from one that gives nothing.
    let mut v = v; let none: HashSet<u64> = v.iter().filter(|d| d.proto.ret == Ret::None).map(|d| d.f.start).collect(); let arm = v.first().is_some_and(|d| d.e.arch == crate::elf::Arch::Arm);
    for d in &mut v { for b in &mut d.b { let mut i = 0; while i < b.d.len() { if let D::Call(r @ Some(_), Tgt::At(a), _) = &mut b.d[i] && none.contains(&if arm { *a & !1 } else { *a }) { let v = r.take().unwrap(); b.d.insert(i + 1, D::Let(v, E::Name("undef".into(), vec![]))); } i += 1 } } }
    let quick = v.first().map_or((0, 0, false), |d| if d.e.arch == crate::elf::Arch::X86 { (d.proto.regs, d.proto.floats, d.proto.sse) } else { (0, 0, false) });
    let odd = v.first().map_or((0, 0, 0), |d| (d.proto.odd, d.proto.ints + if d.e.arch == crate::elf::Arch::Mips { d.proto.mix.count_ones() as usize } else { 0 }, d.proto.lone));
    let mut g: Vec<Gen> = v.into_iter().map(|d| open(d, false)).collect();
    // Each function gets a name of its own, not one the C library already has.
    let mut used: HashSet<String> = HashSet::default(); let mut names: Vec<(u64, String)> = vec![];
    for x in &g { let a = x.d.f.start; let mut n = fname(&x.syms, a); if header(&n).is_some() || dec::libc_text(&n).is_some() { n = format!("own_{n}") } if !used.insert(n.clone()) { n = format!("{n}_{a:x}"); used.insert(n.clone()); } names.push((a, n)); }
    let sigs: HashMap<u64, Sig> = g.iter().map(|x| (x.d.f.start, x.own_sig())).collect();
    let mut objs: BTreeMap<u64, Obj> = BTreeMap::new();
    for x in &g { for (a, o) in &x.objs { match objs.get_mut(a) { None => { objs.insert(*a, o.clone()); } Some(p) => { p.acc.extend(o.acc.iter().copied()); p.span = p.span.max(o.span); p.open |= o.open; p.indexed |= o.indexed; p.joined |= o.joined; p.taken |= o.taken; p.float &= o.float; p.write |= o.write } } } }
    // All callers of a function that is not printed have to agree on what it looks like: the one that passes the most wins.
    let mut outer: HashMap<u64, Sig> = HashMap::default();
    for x in &mut g { let to: Vec<u64> = x.d.b.iter().flat_map(|b| &b.d).filter_map(|d| if let D::Call(_, Tgt::At(a), _) = d { Some(*a) } else { None }).filter(|a| !sigs.contains_key(a)).collect(); for a in to { let s = x.sig(a); match outer.get_mut(&a) { None => { outer.insert(a, s); } Some(o) => { if s.args.len() > o.args.len() { let r = o.ret; *o = s.clone(); if s.ret.w == 0 { o.ret = r } } else if o.ret.w == 0 { o.ret = s.ret } } } } }
    if let Some(x) = g.first_mut() { let own = std::mem::replace(&mut x.objs, objs); x.cluster(); objs = std::mem::replace(&mut x.objs, own); }
    let mut beside: BTreeMap<u64, (u64, i64)> = g.iter().flat_map(|x| x.beside.clone()).collect(); settle(&mut beside);
    let ends: BTreeSet<u64> = g.iter().flat_map(|x| x.ends.iter().copied()).collect();
    let named = { let mut m = g.first().map(|x| (*x.syms).clone()).unwrap_or_default(); for (a, n) in &names { m.insert(*a, (n.clone(), 0)); } std::sync::Arc::new(m) };
    for x in &mut g { x.ends = ends.clone(); x.beside = beside.clone(); x.outer = outer.clone(); x.own = true; x.sigs = sigs.clone(); x.objs = objs.clone(); x.syms = named.clone(); }
    let mut outs = vec![]; for x in &mut g { let body = x.shape(); outs.push(x.write(body)) }
    // The data, once every function has said what it needs.
    for x in &g { for (a, o) in &x.objs { if !objs.contains_key(a) { objs.insert(*a, o.clone()); } } }
    let all: String = outs.iter().map(|o| o.body.as_str()).collect::<Vec<_>>().join("\n"); let bases: HashSet<u64> = objs.iter().filter(|(_, o)| all.contains(&o.name)).flat_map(|(a, _)| [beside.get(a).map(|b| b.0), g.first().and_then(|x| x.holder(*a))]).flatten().collect(); objs.retain(|a, o| bases.contains(a) || all.contains(&o.name));
    // Data that points to more data: bring that along too, as far as it goes.
    if let Some(x) = g.first() { let e = x.e; let z = x.z as u64; let mut work: Vec<u64> = objs.keys().copied().collect(); let mut n = 0;
        while let Some(a) = work.pop() { n += 1; if n > 12000 { break } let o = objs[&a].clone(); let len = x.reach_in(a, &o, &objs).0.min(65536);
            let f = e.fixups(); for (at, v) in &f[f.partition_point(|x| x.0 < a)..f.partition_point(|x| x.0 < a + len)] { if let crate::elf::Fix::Ptr(p) = v && (at - a) % z == 0 && !e.is_code(*p) && e.sections_hold(*p) && facts::Text::new(e).c(*p).is_none_or(|s| s.is_empty() && !e.read_only(*p)) && !objs.contains_key(p) { let name = x.syms.get(p).map(|s| clean(&s.0)).unwrap_or_else(|| format!("data_{p:x}")); let size = x.syms.get(p).map_or(0, |s| s.1); objs.insert(*p, Obj { name, size, acc: BTreeSet::from([(0, x.z)]), indexed: true, taken: true, open: true, ..Obj::default() }); work.push(*p) } } } }
    let mut data = String::new(); let mut brought = vec![]; if let Some(x) = g.first_mut() { x.objs = objs; x.d.lost.clear(); x.data(&all, &mut data); brought = x.objs.iter().map(|(a, o)| (*a, if o.size > 0 { o.size } else { x.extent(*a, o).0.max(x.kind(*a).1 as u64) }, o.name.clone(), !x.e.read_only(*a))).collect(); if let Some(o) = outs.first_mut() { o.gaps.extend(x.d.lost.clone()); o.headers.extend(x.headers.iter().copied()) } }
    // In a check the data has to stay, even where the C only ever writes it.
    if PAD.with(|p| p.get()) { data = data.lines().map(|l| if l.starts_with("static uint") || l.starts_with("static float") || l.starts_with("static double") { &l[7..] } else { l }).collect::<Vec<_>>().join("\n") + "\n" }
    let mut s = String::new(); let mut gaps = vec![];
    let mut heads: BTreeSet<&str> = BTreeSet::from(["stdint.h"]); for o in &outs { heads.extend(&o.headers); gaps.extend(o.gaps.iter().map(|g| if outs.len() > 1 && !g.starts_with("the function ") { format!("{g}, in {}", o.name) } else { g.clone() })) }
    for h in heads { let _ = writeln!(s, "{}", if h == "!gnu" { "#define _GNU_SOURCE".to_string() } else { format!("#include <{h}>") }); }
    s.push('\n');
    let mut seen: HashSet<&str> = HashSet::default(); for o in &outs { for h in &o.helpers { if seen.insert(h) { s.push_str(h) } } } if !seen.is_empty() { s.push('\n') }
    if outs.len() > 1 { for (a, n) in &names { let _ = writeln!(s, "{};", sigs[a].text(n, None)); } s.push('\n') }
    let n = seen.len(); for o in &outs { for h in &o.decls { if seen.insert(h) { s.push_str(h) } } } if seen.len() > n { s.push('\n') }
    s.push_str(&data); if !data.is_empty() { s.push('\n') }
    for (i, o) in outs.iter().enumerate() { if i > 0 { s.push('\n') } s.push_str(&o.body) }
    let s = once(s); gaps.sort(); gaps.dedup();
    let kind = |t: Ty| match t.k { Kd::Ptr(_) => 'p', Kd::Fl => if t.w == 4 { 'f' } else { 'd' }, _ if t.w == 0 => 'v', _ => match (t.w, t.s) { (8, true) => 'l', (8, _) => 'L', (_, true) => 'i', _ => 'u' } }; let g = &sigs[&names[0].0];
    let holes = if outs.len() > 1 { outs.iter().zip(&names).flat_map(|(o, n)| o.gaps.iter().filter(|g| !g.starts_with("the function ")).map(|g| (n.0, o.name.clone(), g.clone()))).collect() } else { vec![] };
    (s, gaps, Shape { holes, name: names[0].1.clone(), args: spread(g.args.iter().map(|t| kind(*t)).collect(), g.ints, g.mix), ret: kind(g.ret), quick, odd, data: brought })
}
/// Follow every place to a table that is not itself a place in another one. Of those that point to each other, the lowest is the table.
fn settle(b: &mut BTreeMap<u64, (u64, i64)>) {
    for v in b.keys().copied().collect::<Vec<_>>() { let mut seen = vec![v]; while let Some(x) = b.get(seen.last().unwrap()) { if let Some(i) = seen.iter().position(|s| *s == x.0) { let low = *seen[i..].iter().min().unwrap(); b.remove(&low); break } seen.push(x.0) } }
    for v in b.keys().copied().collect::<Vec<_>>() { let mut r = b[&v].0; while let Some(x) = b.get(&r) { r = x.0 } b.insert(v, (r, v as i64 - r as i64)); }
}
/// The first function's name and types in the printed C: p pointer, l/L and i/u 64 and 32-bit numbers, d/f floats, v nothing.
pub struct Shape { pub name: String, pub args: Vec<char>, pub ret: char, /** 32-bit x86: arguments in registers, floats in registers, and a float result in xmm0. */ pub quick: (u8, usize, bool), /** Arguments in unusual registers, and how many of all arguments are whole numbers. */ pub odd: (u64, usize, u16), /** Functions that could not be translated in full: where, their name, and what is missing. */ pub holes: Vec<(u64, String, String)>, /** The data the C brings along: where it was, its size, its name in the C, and whether it can change. */ pub data: Vec<(u64, u64, String, bool)> }

// Before leaving single assignment --------------------------------------------------------------------
/// Join tests that lead to the same place, and choices between two values.
fn joins(d: &mut Dec) {
    for _ in 0..200 {
        let preds = d.preds(); let mut hit = false;
        'x: for a in 0..d.b.len() {
            let End::If(c, t, f) = d.b[a].end.clone() else { continue };
            // a ? b : c with nothing else going on.
            for j in [t, f].into_iter().chain(d.succ(t)).collect::<BTreeSet<_>>() {
                let arm = |x: usize| x == j || x != a && preds[x] == [a] && d.b[x].d.is_empty() && d.b[x].phi.is_empty() && d.b[x].end == End::Go(j);
                if !(arm(t) && arm(f)) || t == f || preds[j].len() != 2 || d.b[j].phi.is_empty() || d.b[j].phi.len() > 2 { continue }
                let (pt, pf) = (if t == j { a } else { t }, if f == j { a } else { f });
                let mut lets = vec![];
                for (v, args) in &d.b[j].phi { let g = |p: usize| args.iter().find(|x| x.0 == p).map(|x| x.1.clone()); let (Some(x), Some(y)) = (g(pt), g(pf)) else { continue 'x }; if x.size() + y.size() > 12 || c.size() > 30 || dec::is_undef(&x) || dec::is_undef(&y) { continue 'x } if lets.iter().any(|l| matches!(l, D::Let(q, _) if x.has(&|e| *e == E::R(*q)) || y.has(&|e| *e == E::R(*q)))) { continue 'x } lets.push(D::Let(*v, simp(&sel(c.clone(), x, y)))) }
                if c.has(&|e| matches!(e, E::Ld(..))) && lets.len() > 1 { continue }
                d.b[a].d.extend(lets); d.b[j].phi.clear(); d.b[a].end = End::Go(j); hit = true; break 'x;
            }
            for (b, common) in [(f, t), (t, f)] {
                // A second test that only the first leads to, sharing one way out.
                if b == a || b == common || preds[b] != [a] || !d.b[b].d.is_empty() || !d.b[b].phi.is_empty() { continue }
                let End::If(c2, t2, f2) = d.b[b].end.clone() else { continue };
                if t2 == f2 || (t2 != common && f2 != common) || c.size() + c2.size() > 60 || !truth(&c) || !truth(&c2) { continue }
                let other = if t2 == common { f2 } else { t2 };
                if d.b[common].phi.iter().any(|(_, v)| v.iter().find(|x| x.0 == a).map(|x| &x.1) != v.iter().find(|x| x.0 == b).map(|x| &x.1)) { continue }
                let c1 = if common == t { c.clone() } else { not(c.clone()) }; let c2 = if common == t2 { c2 } else { not(c2) };
                d.b[a].end = End::If(E::Bi(B::Or, 4, Box::new(c1), Box::new(c2)), common, other);
                for (_, v) in &mut d.b[common].phi { v.retain(|x| x.0 != b) }
                for (_, v) in &mut d.b[other].phi { for x in v { if x.0 == b { x.0 = a } } }
                d.b[b].end = End::Stop; hit = true; break 'x;
            }
        }
        if !hit { break }
        d.compact(); crate::tidy::run(d);
    }
}
/// Give values that flow into each other one variable, and put copies where that is not possible.
fn merge(d: &mut Dec) -> HashMap<Reg, Reg> {
    for k in 0..d.b.len() {
        if d.b[k].phi.is_empty() { continue }
        for p in d.preds()[k].clone() { if d.succ(p).len() > 1 {
            let n = d.b.len(); let ip = d.b[k].ip; d.b.push(dec::Blk { ip, code: vec![], d: vec![], end: End::Go(k), phi: vec![] });
            match &mut d.b[p].end { End::If(_, a, b) => { if *a == k { *a = n } if *b == k { *b = n } } End::Switch(_, v, x) => { for y in v { if y.1 == k { y.1 = n } } if *x == k { *x = n } } _ => {} }
            for (_, v) in &mut d.b[k].phi { for x in v { if x.0 == p { x.0 = n } } }
        } }
    }
    let n = d.b.len();
    let uses = |e: &E| { let mut s = HashSet::default(); dec::regs(e, &mut s); s };
    let mut out: Vec<HashSet<Reg>> = vec![HashSet::default(); n]; let mut ins = out.clone();
    let top = |d: &mut Dec, k: usize, mut l: HashSet<Reg>, mut f: Option<&mut dyn FnMut(Reg, &HashSet<Reg>, Option<Reg>)>| -> HashSet<Reg> {
        dec::each_end(&mut d.b[k].end, &mut |e| l.extend(uses(e)));
        for x in d.b[k].d.iter_mut().rev() { let v = match x { D::Let(v, e) => Some((*v, if let E::R(q) = e { Some(*q) } else { None })), D::Call(Some(v), ..) => Some((*v, None)), _ => None }; if let Some((v, c)) = v { if let Some(f) = f.as_mut() { f(v, &l, c) } l.remove(&v); } dec::each_d(x, &mut |e| l.extend(uses(e))) }
        l
    };
    loop {
        let mut any = false;
        for k in (0..n).rev() {
            let mut o = HashSet::default();
            for s in d.succ(k) { o.extend(&ins[s]); for (_, v) in &d.b[s].phi { for x in v { if x.0 == k { o.extend(uses(&x.1)) } } } }
            if o != out[k] { out[k] = o; any = true }
            let mut l = top(d, k, out[k].clone(), None); for p in &d.b[k].phi { l.remove(&p.0); }
            if l != ins[k] { ins[k] = l; any = true }
        }
        if !any { break }
    }
    let mut clash: HashMap<Reg, HashSet<Reg>> = HashMap::default();
    let mut hit = |a: Reg, b: Reg| if a != b { clash.entry(a).or_default().insert(b); clash.entry(b).or_default().insert(a); };
    for k in 0..n {
        let mut f = |v: Reg, l: &HashSet<Reg>, c: Option<Reg>| for x in l { if Some(*x) != c { hit(v, *x) } };
        let l = top(d, k, out[k].clone(), Some(&mut f));
        let ph: Vec<Reg> = d.b[k].phi.iter().map(|p| p.0).collect();
        for p in &ph { for x in &l { hit(*p, *x) } for q in &ph { hit(*p, *q) } }
        if k == 0 { let ps: Vec<Reg> = d.params.iter().map(|p| p.0).collect(); for p in &ps { for x in &l { hit(*p, *x) } for q in &ps { hit(*p, *q) } } }
    }
    let mut rep: HashMap<Reg, Reg> = HashMap::default(); let mut group: HashMap<Reg, Vec<Reg>> = HashMap::default();
    let find = |rep: &HashMap<Reg, Reg>, x: Reg| rep.get(&x).copied().unwrap_or(x);
    let pairs: Vec<(Reg, Reg)> = d.b.iter().flat_map(|b| b.phi.iter().flat_map(|(v, a)| a.iter().filter_map(move |x| if let E::R(q) = x.1 && q != SP0 { Some((*v, q)) } else { None }))).chain(d.b.iter().flat_map(|b| b.d.iter().filter_map(|x| if let D::Let(v, E::R(q)) = x && *q != SP0 { Some((*v, *q)) } else { None }))).collect();
    // On a 32-bit machine a parameter holds four bytes, so a value of eight must not share its variable.
    let slim: HashSet<Reg> = if d.ptr() == 4 { d.params.iter().filter(|p| !p.1 && !d.wides.contains(&p.0)).map(|p| p.0).collect() } else { HashSet::default() }; let mut big: HashSet<Reg> = HashSet::default();
    if !slim.is_empty() { let calls: Vec<(Reg, u64)> = d.b.iter().flat_map(|b| &b.d).filter_map(|x| if let D::Call(Some(v), Tgt::At(a), _) = x { Some((*v, *a)) } else { None }).collect(); for (v, a) in calls { if d.proto_of(a).wide { big.insert(v); } }
        fn eight(e: &E, big: &HashSet<Reg>) -> bool { match e { E::Bi(o, 8, ..) => !o.test(), E::Un(_, 8, _) | E::Ld(_, 8) => true, E::Sel(_, a, b) => eight(a, big) || eight(b, big), E::R(q) => big.contains(q), _ => false } } loop { let n = big.len(); for b in &d.b { for x in &b.d { if let D::Let(v, e) = x && eight(e, &big) { big.insert(*v); } } for (v, a) in &b.phi { if a.iter().any(|x| eight(&x.1, &big)) { big.insert(*v); } } } if big.len() == n { break } } }
    for (a, b) in pairs {
        let (x, y) = (find(&rep, a), find(&rep, b)); if x == y { continue }
        let (gx, gy) = (group.get(&x).cloned().unwrap_or(vec![x]), group.get(&y).cloned().unwrap_or(vec![y]));
        if gx.iter().any(|p| clash.get(p).is_some_and(|c| gy.iter().any(|q| c.contains(q)))) { continue }
        let has = |g: &[Reg], s: &HashSet<Reg>| g.iter().any(|v| s.contains(v)); if has(&gx, &slim) && has(&gy, &big) || has(&gy, &slim) && has(&gx, &big) { continue }
        let root = x.min(y); let all: Vec<Reg> = gx.into_iter().chain(gy).collect();
        for m in &all { rep.insert(*m, root); } group.remove(&x); group.remove(&y); group.insert(root, all);
    }
    // Copies at the end of each block that leads to a choice.
    for k in 0..n {
        for i in 0..d.b[k].phi.len() { let _ = i; }
        let phi = std::mem::take(&mut d.b[k].phi);
        let mut by: BTreeMap<usize, Vec<(Reg, E)>> = BTreeMap::new();
        for (v, a) in phi { for (p, e) in a { if dec::is_undef(&e) { continue } by.entry(p).or_default().push((v, e)) } }
        for (p, v) in by {
            let rename = |e: &E| dec::subst(e, &mut |x| if let E::R(q) = x { let r = find(&rep, *q); (r != *q).then_some(E::R(r)) } else { None });
            let mut left: Vec<(Reg, E)> = v.iter().map(|(v, e)| (find(&rep, *v), rename(e))).filter(|(v, e)| *e != E::R(*v)).collect();
            left.dedup();
            while !left.is_empty() {
                let free = (0..left.len()).find(|&i| !left.iter().enumerate().any(|(j, x)| j != i && x.1.has(&|e| *e == E::R(left[i].0))));
                match free { Some(i) => { let (v, e) = left.remove(i); d.b[p].d.push(D::Let(v, e)) } None => { let t = d.next; d.next += 1; let (v, _) = left[0]; d.b[p].d.push(D::Let(t, E::R(v))); for x in &mut left { x.1 = dec::subst(&x.1, &mut |e| (*e == E::R(v)).then_some(E::R(t))) } } }
            }
        }
    }
    for b in &mut d.b {
        let mut f = |e: &mut E| *e = dec::subst(e, &mut |x| if let E::R(q) = x { let r = find(&rep, *q); (r != *q).then_some(E::R(r)) } else { None });
        for x in &mut b.d { dec::each_d(x, &mut f); match x { D::Let(v, _) | D::Call(Some(v), ..) => *v = find(&rep, *v), _ => {} } }
        dec::each_end(&mut b.end, &mut f);
        b.d.retain(|x| !matches!(x, D::Let(v, E::R(q)) if v == q));
    }
    rep
}
/// Sums as a list of terms and a constant.
fn terms(e: &E, z: u8, o: &mut Vec<E>, c: &mut i64) { match e { E::K(v) => *c += sx(*v, z), E::Un(U::Zx, w, a) if z == 4 && *w >= 4 => terms(a, z, o, c), E::Bi(B::Add, w, a, b) if *w == z => { terms(a, z, o, c); terms(b, z, o, c) } e => o.push(e.clone()) } }
/// A term as something times a constant.
fn scaled(e: &E) -> (E, u64) { match e { E::Bi(B::Mul, _, a, b) if let E::K(k) = **b => ((**a).clone(), k), E::Bi(B::Shl, _, a, b) if let E::K(k) = **b && k < 32 => ((**a).clone(), 1 << k), e => (e.clone(), 1) } }
#[derive(Clone, Copy)]
enum Us { Int(u8, i32), Fl(u8), Any(u8), Ptr, Adr(u8) }

impl<'a> Gen<'a> {
    fn var(&mut self, r: Reg) -> &mut Var { self.v.entry(r).or_insert(Var { name: String::new(), ty: int(8, false), defw: 0, usew: 0, fl: 0, flw: 0, sg: 0, ptr: 0, acc: BTreeSet::new(), odd: false, param: false, steps: false, hint: None, defs: 0, whole: false }) }
    /// Is this constant an address the function refers to?
    fn addr(&self, v: u64) -> bool { v > 0xff && self.e.mapped(v) && (self.refs.contains(&v) || self.objs.contains_key(&v) || !self.e.pie && v > 0x1000 && self.e.sections_hold(v)) }

    // Types ------------------------------------------------------------------------------------------
    fn types(&mut self) {
        for (r, f) in self.d.params.clone() { let v = self.var(r); v.param = true; if f { v.fl += 100; } }
        let sure: Vec<(Reg, u8)> = self.d.fwide.iter().map(|x| (*x.0, *x.1)).filter(|x| self.d.params.iter().any(|p| p.0 == x.0)).collect();
        let blocks = std::mem::take(&mut self.d.b);
        for b in &blocks { for x in &b.d { match x { D::Let(v, e) => self.vals.entry(*v).or_default().push(e.clone()), D::Call(Some(v), ..) => self.vals.entry(*v).or_default().push(E::Name("call".into(), vec![])), _ => {} } } if let End::If(c, ..) = &b.end { self.tests.push(c.clone()) } }
        for b in &blocks {
            for x in &b.d { match x {
                D::Let(v, e) => { let v = *v; self.var(v).defs += 1; if let E::Bi(o, 8, ..) = e && !o.float() && !o.test() { self.var(v).whole = true } let own = |e: &E| *e == E::R(v); if let E::Bi(B::Add, _, a, b) = e && own(a) && let E::K(k) = **b { self.var(v).steps = true; if let E::K(_) = **b { let odd = sx(k, self.z); self.var(v).acc.insert(0); let x = self.var(v); if odd % 8 != 0 { x.odd |= odd % 4 != 0 && false } } } let u = if e.has(&|x| matches!(x, E::Bi(o, ..) if o.float() && !o.test())) || matches!(e, E::Un(U::SF(_) | U::UF(_) | U::FF(_) | U::FSqrt | U::FNeg | U::FAbs | U::FFloor | U::FCeil | U::FTrunc | U::FNear | U::FAway, ..) | E::Fma(..)) && !matches!(e, E::Bi(o, ..) if o.test()) { if let Some(w) = flw(e) { let x = self.var(v); x.fl += 3; x.flw = w; Us::Fl(w) } else { Us::Any(8) } } else { Us::Any(8) }; self.walk(e, u) }
                D::St(a, v, w) => { self.adr(a, if flw(v) == Some(*w) && *w >= 4 { *w | 64 } else { *w }, true); self.walk(v, if flw(v).is_some() { Us::Fl(*w) } else { Us::Any(*w) }) }
                D::Call(r, t, v) => {
                    let sig = if let Tgt::Name(n) = t { dec::libc_text(n) } else { None };
                    let kinds: Vec<char> = sig.map_or(vec![], |s| s[1..].chars().filter(|c| *c != '.').collect());
                    let ints = v.len() - kinds.iter().filter(|c| matches!(c, 'd' | 'f')).count().min(v.len());
                    let (mut i, mut f) = (0, 0); let mut order = vec![Us::Any(8); v.len()];
                    for c in &kinds { match c { 'd' | 'f' => { if ints + f < v.len() { order[ints + f] = Us::Fl(if *c == 'd' { 8 } else { 4 }); f += 1 } } c => { if i < ints { order[i] = if *c == 'p' { Us::Ptr } else { Us::Any(8) }; i += 1 } } } }
                    if let Tgt::Name(n) = t && let Some(a) = dec::text_args(n).1.and_then(|f| v.get(f)).and_then(|e| e.known()) && let Some(s) = facts::Text::new(self.e).short(a) {
                        let m = dec::format_kinds(s, n.contains("scanf"), self.e.format == "PE"); let fl = m.iter().filter(|c| **c == 'd').count(); let (mut i, mut f) = (kinds.len(), v.len() - fl.min(v.len()));
                        for c in m { if c == 'd' { if f < v.len() { order[f] = Us::Fl(8); f += 1 } } else if i < v.len() { order[i] = match c { 's' | 'p' => Us::Ptr, 'i' => Us::Any(4), _ => Us::Any(8) }; i += 1 } }
                    }
                    if let Tgt::At(a) = t { let p = self.d.proto_of(*a); if p.vararg.is_none() { for k in p.ints.min(v.len())..v.len() { order[k] = Us::Fl(if p.short >> (k - p.ints).min(31) & 1 != 0 { 4 } else { 8 }) } } for k in 0..p.ints.min(v.len()).min(32) { if p.ptrs >> k & 1 != 0 { order[k] = Us::Ptr } } }
                    for (e, u) in v.iter().zip(order) { self.walk(e, u) }
                    if let Tgt::Ptr(e) = t { self.walk(e, Us::Any(8)) }
                    if let Some(r) = r { let k = sig.and_then(|s| s.chars().next()); let hint = if let Tgt::Name(n) = t { Some(match n.as_str() { "strlen" | "strnlen" => "len", "malloc" | "calloc" | "realloc" | "_Znwm" | "_Znam" => "mem", "open" | "open64" | "openat" | "socket" => "fd", "fopen" | "fopen64" => "file", "getenv" => "env", "read" | "recv" | "fread" => "got", "time" => "now", "strchr" | "strstr" | "memchr" | "strrchr" => "pos", "strcmp" | "strncmp" | "memcmp" | "strcasecmp" => "cmp", "fork" => "pid", _ => "" }).filter(|x| !x.is_empty()) } else { None }; let full = if matches!(t, Tgt::At(a) if self.d.proto_of(*a).wide) { 8 } else { self.z }; let x = self.var(*r); x.defs += 1; x.hint = x.hint.or(hint); match k { Some('w') => { x.defw = x.defw.max(4); x.sg += 1 } Some('p') => { x.defw = full; x.ptr += 1 } Some('d') => { x.fl += 5; x.flw = 8 } Some('f') => { x.fl += 5; x.flw = 4 } _ => x.defw = full } }
                }
                D::Raw(_) => {}
            } }
            match &b.end { End::If(c, ..) => self.walk(c, Us::Int(4, 0)), End::Switch(c, ..) | End::Lost(c) => self.walk(c, Us::Any(8)), End::Ret(Some(e)) => { let u = match self.d.proto.ret { Ret::F4 => Us::Fl(4), Ret::F8 => Us::Fl(8), _ => Us::Any(8) }; self.walk(e, u) } _ => {} }
        }
        // Widths flow from definitions; pointers and floats flow through copies.
        for _ in 0..12 {
            let mut any = false;
            for b in &blocks { for x in &b.d { if let D::Let(v, e) = x {
                let w = self.width(e);
                let o = self.var(*v); if w > o.defw { o.defw = w; any = true }
                let from = match e { E::R(q) => Some(*q), E::Bi(B::Add, _, a, b) if matches!(**b, E::K(_)) => if let E::R(q) = **a { Some(q) } else { None }, _ => None };
                if let Some(q) = from && q != *v { let (a, b) = (self.var(*v).clone(), self.var(q).clone()); if a.ptr > 0 && b.ptr == 0 { self.var(q).ptr = 1; any = true } if b.ptr > 0 && a.ptr == 0 { self.var(*v).ptr = 1; any = true } if matches!(e, E::R(_)) { if a.fl > 0 && b.fl == 0 && b.ptr == 0 { let w = a.flw; let x = self.var(q); x.fl = 1; x.flw = w; any = true } if b.fl > 0 && a.fl == 0 && a.ptr == 0 { let w = b.flw; let x = self.var(*v); x.fl = 1; x.flw = w; any = true } } let j: BTreeSet<u8> = a.acc.union(&b.acc).copied().collect(); let odd = a.odd | b.odd; for y in [*v, q] { let x = self.var(y); if x.acc != j || x.odd != odd { x.acc = j.clone(); x.odd = odd; any = true } } }
            } } }
            if !any { break }
        }
        // Steps and offsets that do not fit the element size make it a pointer to bytes.
        let mut plus: Vec<(Reg, i64)> = vec![];
        for b in &blocks { for x in &b.d { if let D::Let(_, E::Bi(B::Add, _, a, b)) = x && let (E::R(q), E::K(k)) = (&**a, &**b) { plus.push((*q, sx(*k, self.z))) } } }
        for (q, k) in plus { let z = self.z; let x = self.var(q); if x.ptr > 0 && let Some(w) = x.acc.iter().map(|w| esz(*w)).max() && w > 1 && k % w as i64 != 0 && z > 0 { x.odd = true } }
        let z = self.z;
        let wides = self.d.wides.clone();
        for (r, x) in self.v.iter_mut() {
            x.acc.remove(&0); if (x.whole || !x.param && x.defw > 4 && x.usew > 4) && x.flw == 4 { x.fl = 0; x.flw = 0 } if x.param && x.fl <= 0 && !wides.contains(r) { x.usew = x.usew.min(z) }
            let w = if x.param { x.usew.max(if wides.contains(r) { 8 } else { 1 }) } else { x.defw.min(x.usew.max(1)).max(1) };
            let w = if w > 4 { 8 } else if w > 2 { 4 } else { w };
            x.ty = if x.fl > 0 && x.ptr == 0 { Ty { w: if x.flw == 0 { 8 } else { x.flw }, s: true, sx: false, k: Kd::Fl } } else if x.ptr > 0 && (w == z || x.param) { Ty { w: z, s: false, sx: false, k: Kd::Ptr(if x.acc.len() == 1 && !x.odd { *x.acc.first().unwrap() } else { 1 }) } } else { int(if x.param { w.max(4) } else { w }, x.sg > 0) };
        }
        for (r, w) in sure { self.var(r).ty = Ty { w, s: true, sx: false, k: Kd::Fl } }
        // One kind of element for pointers that are copies of each other.
        for _ in 0..4 { for b in &blocks { for x in &b.d { if let D::Let(v, e) = x { let q = match e { E::R(q) => *q, E::Bi(B::Add, _, a, _) => if let E::R(q) = **a { q } else { continue }, _ => continue }; if let (Some(a), Some(b)) = (self.v.get(v).map(|x| x.ty), self.v.get(&q).map(|x| x.ty)) && let (Kd::Ptr(m), Kd::Ptr(n)) = (a.k, b.k) && m != n { let m = if self.v[v].acc.is_empty() { n } else if self.v[&q].acc.is_empty() { m } else { 1 }; self.v.get_mut(v).unwrap().ty.k = Kd::Ptr(m); self.v.get_mut(&q).unwrap().ty.k = Kd::Ptr(m) } } } } }
        // Names.
        let mut n = 0; let mut used: HashSet<String> = HashSet::default();
        for (r, _) in spread(self.d.params.clone(), self.d.proto.ints, self.d.proto.mix) { n += 1; self.var(r).name = format!("a{n}"); }
        let mut seen: Vec<Reg> = vec![];
        for b in &blocks { for x in &b.d { if let D::Let(v, _) | D::Call(Some(v), ..) = x && !seen.contains(v) { seen.push(*v) } } }
        let loopish = ["i", "j", "k", "m", "n"]; let mut li = 0; let mut c = 0; let mut pc = 0;
        for v in seen {
            let x = self.v.get(&v).unwrap().clone(); if x.param { continue }
            let mut name = if let Some(h) = x.hint { h.to_string() } else if x.steps && x.ty.k == Kd::Int && li < loopish.len() { li += 1; loopish[li - 1].into() } else if matches!(x.ty.k, Kd::Ptr(_)) { pc += 1; if pc == 1 { "p".into() } else { format!("p{pc}") } } else { c += 1; format!("v{c}") };
            let base = name.clone(); let mut t = 1; while !used.insert(name.clone()) { t += 1; name = format!("{base}{t}") }
            self.v.get_mut(&v).unwrap().name = name;
        }
        self.d.b = blocks;
        // What comes back.
        let rets: Vec<E> = self.d.b.iter().filter_map(|b| if let End::Ret(Some(e)) = &b.end { Some(e.clone()) } else { None }).collect();
        self.retty = match self.d.proto.ret { Ret::None => int(0, false), Ret::F4 => Ty { w: 4, s: true, sx: false, k: Kd::Fl }, Ret::F8 => Ty { w: 8, s: true, sx: false, k: Kd::Fl }, _ if self.d.proto.wide => int(8, false), _ => {
            let sx4 = |e: &E| matches!(e, E::Un(U::Sx, 4, _)) || matches!(e, E::K(v) if sx(*v, 8) == sx(*v, 4));
            if !rets.is_empty() && rets.iter().all(sx4) { Ty { sx: self.z == 8, ..int(4, true) } } else { let w = rets.iter().map(|e| self.width(e)).max().unwrap_or(self.z).min(self.z); let sg = rets.iter().any(|e| matches!(e, E::K(v) if w == 4 && *v >> 31 == 1 || w == 8 && *v >> 63 == 1)) || rets.iter().all(|e| matches!(e, E::R(v) if self.v.get(v).is_some_and(|x| x.ty.s))); if let [E::R(v)] = rets[..] && let Some(t) = self.v.get(&v).map(|x| x.ty) && let Kd::Ptr(_) = t.k { t } else { int(w.max(4), sg) } } } };
    }
    /// How many low bytes of the value can be anything but zero.
    fn width(&self, e: &E) -> u8 {
        if let E::R(v) = e && let Some(x) = self.v.get(v) && !x.name.is_empty() && x.ty.k == Kd::Int { return x.ty.w }
        let r = |v: u64| if v <= 0xff { 1 } else if v <= 0xffff { 2 } else if v <= u32::MAX as u64 { 4 } else { 8 };
        match e {
            E::K(v) => if self.addr(*v) { self.z } else { r(*v) }, E::R(v) => self.v.get(v).map_or(8, |x| if x.param && self.z == 4 && x.fl <= 0 && !self.d.wides.contains(v) { 4 } else if x.param || x.fl > 0 { 8 } else { x.defw.max(1) }), E::Ld(_, w) => *w, E::Cc(..) | E::Of(..) => 1,
            E::Un(U::Zx, w, a) => self.width(a).min(*w), E::Un(U::Sx, ..) => 8, E::Un(U::SF(w) | U::UF(w) | U::FF(w) | U::FS(w) | U::FU(w) | U::FX(w), ..) => *w, E::Un(U::Clz | U::Ctz | U::Pop | U::Clo, ..) => 1, E::Un(_, w, _) => *w,
            E::Bi(B::And, _, a, b) => self.width(a).min(self.width(b)), E::Bi(B::Or | B::Xor, _, a, b) => self.width(a).max(self.width(b)), E::Bi(o, ..) if o.test() => 1, E::Bi(B::Shr, w, a, b) => { let x = self.width(a).min(*w); if let E::K(k) = **b { x.saturating_sub((k / 8).min(8) as u8).max(1).next_power_of_two() } else { x } } E::Bi(B::DivU | B::RemU, w, a, _) => self.width(a).min(*w), E::Bi(_, w, ..) => *w,
            E::Sel(_, a, b) => self.width(a).max(self.width(b)), E::Fma(w, _) | E::Div2(_, _, w, _) => *w, E::Name(..) => 8,
        }
    }
    fn walk(&mut self, e: &E, u: Us) {
        match e {
            E::K(v) => if self.addr(*v) { if let Us::Adr(_) | Us::Ptr | Us::Any(_) = u { self.object(*v, None, false, false) } },
            E::R(r) if *r == SP0 => {}
            E::R(r) => { let z = self.z; let x = self.var(*r); match u { Us::Int(w, s) => { x.usew = x.usew.max(w); x.sg += s; if x.fl < 50 { x.fl -= 1 } } Us::Fl(w) => { x.usew = x.usew.max(w); x.fl += 2; x.flw = x.flw.max(w) } Us::Any(w) => x.usew = x.usew.max(w), Us::Ptr => { x.usew = z; x.ptr += 1 } Us::Adr(w) => { x.usew = z; x.ptr += 1; x.acc.insert(w); } } }
            E::Ld(a, w) => { let u = if *w < 4 { Us::Any(8) } else { u }; self.adr(a, if matches!(u, Us::Fl(_)) { *w | 64 } else { *w }, false); if let Us::Fl(_) = u && let E::K(v) = **a && let Some(o) = self.objs.get_mut(&v) { o.float = true } }
            E::Un(o, w, a) => { let q = match o { U::Zx => match u { Us::Fl(f) if f == *w => u, Us::Adr(_) | Us::Ptr => Us::Any(*w), _ => Us::Int(*w, 0) }, U::Sx | U::SF(_) => Us::Int(*w, 2), U::UF(_) => Us::Int(*w, -1), U::Neg | U::Not | U::Clz | U::Ctz | U::Pop | U::Bswap | U::Rbit | U::Clo => Us::Int(*w, 0), _ => Us::Fl(*w) }; self.walk(a, q) }
            E::Bi(o, w, a, b) => {
                if o.float() { self.walk(a, Us::Fl(*w)); self.walk(b, Us::Fl(*w)); return }
                if *w == self.z && matches!(o, B::Add) && matches!(u, Us::Ptr | Us::Adr(_) | Us::Any(8)) && !matches!(u, Us::Any(_)) { self.adr(e, 0, false); return }
                let s = match o { B::LtS | B::LeS | B::DivS | B::RemS | B::Sar | B::MulHS => 2, B::LtU | B::LeU | B::DivU | B::RemU | B::Shr | B::MulHU => -1, _ => 0 };
                self.walk(a, if s == 0 && matches!(o, B::Add | B::Sub | B::Eq | B::Ne) && *w == self.z { Us::Any(*w) } else { Us::Int(*w, s) });
                self.walk(b, if matches!(o, B::Shl | B::Shr | B::Sar | B::Ror) { Us::Int(1, 0) } else if s == 0 && *w == self.z { Us::Any(*w) } else { Us::Int(*w, s) })
            }
            E::Sel(c, a, b) => { self.walk(c, Us::Int(4, 0)); self.walk(a, u); self.walk(b, u) }
            E::Of(_, l) => { for x in [&l.a, &l.b, &l.c] { self.walk(x, Us::Int(l.w, 0)) } }
            E::Fma(w, x) => for x in x.iter() { self.walk(x, Us::Fl(*w)) }, E::Div2(s, _, w, x) => for x in x.iter() { self.walk(x, Us::Int(*w, if *s { 1 } else { -1 })) },
            E::Name(n, v) if lib_op(n) => for x in v { self.walk(x, Us::Fl(8)) }, E::Name(_, v) => for x in v { self.walk(x, Us::Any(8)) }, E::Cc(..) => {}
        }
    }
    /// An address used to reach `w` bytes (0: only passed on).
    fn adr(&mut self, a: &E, code: u8, store: bool) {
        let w = esz(code);
        let (mut t, mut c) = (vec![], 0); terms(a, self.z, &mut t, &mut c);
        if t.is_empty() { if self.e.mapped(c as u64) && (self.e.sections_hold(c as u64) || self.refs.contains(&(c as u64))) { self.object(c as u64, (w > 0).then_some((0, w)), false, store) } return }
        let plain: Vec<usize> = (0..t.len()).filter(|&i| matches!(t[i], E::R(_))).collect();
        // Of two registers added up, the one that starts from a small number is the index.
        let counts = |i: usize| matches!(t[i], E::R(r) if self.vals.get(&r).is_some_and(|v| v.iter().any(|e| matches!(e, E::K(k) if *k < 4096))));
        let plain: Vec<usize> = if plain.len() > 1 && plain.iter().any(|i| !counts(*i)) { plain.into_iter().filter(|i| !counts(*i)).collect() } else { plain };
        let base = if plain.len() == 1 && (plain[0] == 0 || t.len() > 1 && !self.e.sections_hold(c as u64)) { Some(plain[0]) } else if !self.e.mapped(c as u64) || !self.e.sections_hold(c as u64) { plain.iter().copied().find(|&i| if let E::R(r) = t[i] { r != SP0 && self.v.get(&r).is_some_and(|x| x.ptr > 0) } else { false }).or(plain.first().copied()).filter(|&i| t[i] != E::R(SP0)) } else { None };
        // With nothing but an index added to it, the constant has to be the address, whether or not the code names it.
        if self.e.mapped(c as u64) && (self.addr(c as u64) || w > 0 && plain.is_empty() && c > 0xfff) && self.e.sections_hold(c as u64) { self.object(c as u64, (w > 0).then_some((0, w)), true, store); if code & 64 != 0 && let Some(o) = self.objs.get_mut(&(c as u64)) { o.float = true } let far = t.iter().try_fold(0u64, |n, x| self.most(x, 0).and_then(|m| n.checked_add(m))).filter(|m| *m < 1 << 20); if let Some(o) = self.objs.get_mut(&(c as u64)) { match far { Some(m) => o.span = o.span.max(m + w.max(1) as u64), None => o.open = true } } for x in &t { let (x, _) = scaled(x); self.walk(&x, Us::Any(8)) } return }
        for (i, x) in t.iter().enumerate() { if Some(i) == base { self.walk(x, if w > 0 { Us::Adr(code) } else { Us::Ptr }); if let E::R(r) = x && w > 0 { let bad = c % w as i64 != 0 || t.iter().enumerate().any(|(j, y)| j != i && scaled(y).1 % w as u64 != 0); if bad { self.var(*r).odd = true } } } else { let (x, _) = scaled(x); self.walk(&x, Us::Any(8)) } }
    }
    /// Can this shift count reach the width of what is shifted, which C leaves undefined?
    fn over(&self, b: &E, w: u8) -> bool { if b.known().is_some() { return false } let top = self.most(b, 0).unwrap_or(u64::MAX).min(crate::tidy::may(b)); top >= w as u64 * 8 && !(w < 4 && top < 32) }
    /// The largest value something can have, where the code makes that plain.
    fn most(&self, e: &E, deep: u8) -> Option<u64> {
        if deep > 8 { return None }
        let m = |e: &E| self.most(e, deep + 1); let cap = |w: u8| if w >= 8 { None } else { Some((1u64 << (w * 8)) - 1) };
        match e {
            E::K(k) => Some(*k), E::Ld(_, w) => if *w < 4 { cap(*w) } else { None },
            E::Un(U::Zx, w, a) => match (m(a), cap(*w)) { (Some(a), Some(b)) => Some(a.min(b)), (a, b) => a.or(if *w < 4 { b } else { None }) },
            E::Un(U::Pop | U::Clz | U::Ctz, w, _) => Some(*w as u64 * 8), E::Un(U::Sx, w, a) => m(a).filter(|a| *a < 1 << (w * 8 - 1)),
            E::Bi(o, ..) if o.test() => Some(1), E::Of(..) => Some(1), E::Sel(_, a, b) => Some(m(a)?.max(m(b)?)),
            E::Bi(B::And, _, a, b) => match (m(a), m(b)) { (Some(a), Some(b)) => Some(a.min(b)), (a, b) => a.or(b) },
            E::Bi(B::Or | B::Xor, _, a, b) => { let n = m(a)?.max(m(b)?); Some(if n == 0 { 0 } else { u64::MAX >> n.leading_zeros() }) }
            E::Bi(B::Add, _, a, b) => m(a)?.checked_add(m(b)?).filter(|n| *n < 1 << 40), E::Bi(B::Mul, _, a, b) => m(a)?.checked_mul(m(b)?),
            E::Bi(B::Shl, _, a, b) => { let k = b.known().filter(|k| *k < 40)?; m(a)?.checked_mul(1 << k) }
            E::Bi(B::Shr, w, a, b) => { let k = b.known().filter(|k| *k < *w as u64 * 8)?; Some(match m(a).or(cap(*w)) { Some(a) => a >> k, None => u64::MAX >> k }) }
            E::Bi(B::RemU, _, _, b) => b.known().and_then(|k| k.checked_sub(1)), E::Bi(B::DivU, _, a, b) => Some(m(a)? / b.known().filter(|k| *k > 0)?),
            E::R(r) => {
                let v = self.vals.get(r)?; let own = |e: &E| matches!(e, E::Bi(B::Add, _, a, b) if **a == E::R(*r) && matches!(**b, E::K(_)));
                let start = v.iter().filter(|e| !own(e)).try_fold(0, |n: u64, e| m(e).map(|m| n.max(m)));
                if !v.iter().any(own) { return start }
                // A counter: it stops where it is compared.
                let mut end: Option<u64> = None;
                for c in &self.tests { let mut all = vec![c]; while let Some(c) = all.pop() { match c { E::Bi(B::And | B::Or, _, a, b) => { all.push(a); all.push(b) } E::Bi(B::Ne | B::Eq | B::LtU | B::LeU | B::LtS | B::LeS, _, a, b) => { let bare = |e: &E| { let mut e = e; while let E::Un(U::Zx | U::Sx, _, a) = e { e = a } *e == E::R(*r) || own(e) }; for (x, y) in [(a, b), (b, a)] { if bare(x) && let Some(k) = y.known() { end = Some(end.map_or(k, |e| e.max(k))) } } } _ => {} } } }
                Some(start?.max(end?))
            }
            _ => None,
        }
    }
    /// The same, but never more than is sensible to print.
    fn extent(&self, a: u64, o: &Obj) -> (u64, bool) { let (n, sure) = self.reach(a, o); (if self.own { n.min(if sure { 65536 } else { 12288 }) } else { n }, sure) }
    /// Is this data printed as a table of addresses with a name of its own?
    fn packs(&self, a: u64, o: &Obj) -> bool { let z = self.z as u64; let n = self.extent(a, o).0; let f = self.e.fixups(); let f = &f[f.partition_point(|x| x.0 < a)..f.partition_point(|x| x.0 < a + n)]; let mut any = false; for (at, v) in f { if let crate::elf::Fix::Ptr(_) = v { any = true; if at % z != 0 { return false } } } any && n >= z && a % z == 0 }
    /// Data that lies within a table printed under a name of its own: the table, and how far in.
    fn within(&self, a: u64) -> Option<(u64, u64)> {
        if let Some((r, off)) = self.beside.get(&a) && self.objs.contains_key(r) { return Some((*r, *off as u64)) }
        for (b, o) in self.objs.range(..a).rev().filter(|x| !self.beside.contains_key(x.0)).take(40) { if (o.size > 0 || o.taken || o.indexed || o.joined) && self.kind(*b).0.is_some() { let n = self.extent(*b, o).0; if a < b + n { return Some((*b, a - b)) } if o.size > 0 { return None } } }
        None
    }
    /// The name of such data, spelled out as a place in the table.
    fn inside_of(&self, a: u64, o: &Obj, c: u64, off: u64) -> String { let (k, n) = self.kind(a); let t = if o.float { if n == 4 { "float".to_string() } else { "double".into() } } else { format!("uint{}_t", n * 8) }; let q = if self.e.read_only(a) { "const " } else { "" }; let p = format!("(({q}{t} *)(({q}uint8_t *){}{} {} {}))", if self.kind(c).0.is_none() { "&" } else { "" }, self.objs[&c].name, if (off as i64) < 0 { "-" } else { "+" }, (off as i64).unsigned_abs()); format!("#define {} {}", o.name, if k.is_none() { format!("(*{p})") } else { p }) }
    /// A forward declaration for a piece of data.
    fn head(&self, a: u64, o: &Obj, bytes: u64, _sure: bool) -> String { if let Some((c, off)) = self.within(a) { let x = &self.objs[&c]; let (b, s) = self.extent(c, x); return format!("{}\n{}", self.head(c, x, b, s), self.inside_of(a, o, c, off)) } let (k, n) = self.kind(a); let c = if self.e.read_only(a) { "const " } else { "" }; let t = if o.float { if n == 4 { "float".to_string() } else { "double".into() } } else { format!("uint{}_t", n * 8) }; if self.packs(a, o) { let w = tyname(int(self.z, false)); let p = if k.is_some() { ahead(bytes, self.e.read_only(a)) } else { 0 }; format!("static {c}{w} {}_[{}];\n#define {} {}", o.name, bytes.div_ceil(self.z as u64) + 2 * p, o.name, match k { None => format!("(*({c}{t} *){}_)", o.name), Some(_) => format!("(({c}{t} *){})", front(&o.name, p)) }) } else { match k { None => format!("static {c}{t} {};", o.name), Some(_) => { let p = ahead(bytes, self.e.read_only(a)); let m = padded(bytes, n, self.e.read_only(a)).div_ceil(n as u64).max(1); if p == 0 { format!("static {c}{t} {}[{m}];", o.name) } else { format!("static {c}{t} {}_[{}];\n#define {} {}", o.name, m + p, o.name, front(&o.name, p)) } } } } }
    /// How many bytes of the program's data a table takes, and whether that is certain.
    fn reach(&self, a: u64, o: &Obj) -> (u64, bool) { self.reach_in(a, o, &self.objs) }
    fn reach_in(&self, a: u64, o: &Obj, objs: &BTreeMap<u64, Obj>) -> (u64, bool) {
        if o.size > 0 { return (o.size, true) }
        let stop = |t: u64| -> u64 { let s = self.e.secs.iter().find(|s| s.va != 0 && t >= s.va && t - s.va < s.len as u64).map_or(0, |s| s.va + s.len as u64); let ok = |k: &u64| !self.beside.get(k).is_some_and(|x| x.0 == t && !self.ends.contains(k)) && !((o.taken || o.indexed) && !self.syms.contains_key(k) && objs.get(k).is_some_and(|x| !x.taken && !x.indexed));
            let a = self.marks[self.marks.partition_point(|k| *k <= t)..].iter().copied().find(|k| ok(k)).unwrap_or(u64::MAX); let b = objs.range((std::ops::Bound::Excluded(t), std::ops::Bound::Unbounded)).map(|x| *x.0).take_while(|k| *k < a.min(s)).find(|k| ok(k)).unwrap_or(u64::MAX); s.min(a).min(b) };
        let room = stop(a).saturating_sub(a);
        if o.span > 0 && !o.open && !o.taken { let n = self.e.secs.iter().find(|s| s.va != 0 && a >= s.va && a - s.va < s.len as u64).map_or(0, |s| s.va + s.len as u64 - a); return (o.span.min(n), true) }
        (room.max(o.span), false)
    }
    fn object(&mut self, a: u64, acc: Option<(i64, u8)>, indexed: bool, write: bool) {
        if self.e.is_code(a) && self.syms.contains_key(&a) || self.e.func_at(a).is_some_and(|f| f.start == a) { return }
        let name = self.syms.get(&a).map(|s| clean(&s.0)).unwrap_or_else(|| format!("data_{a:x}"));
        let size = self.syms.get(&a).map_or(0, |s| s.1);
        let o = self.objs.entry(a).or_insert(Obj { name, size, ..Obj::default() });
        match acc { Some(x) => { o.acc.insert(x); } None => o.taken = true } o.indexed |= indexed; o.write |= write;
    }

    // Shape ------------------------------------------------------------------------------------------
    fn shape(&mut self) -> Vec<N> {
        // Empty blocks in between only blur the picture.
        for k in 0..self.d.b.len() { for s in self.d.succ(k) { let mut t = s; let mut n = 0; while self.d.b[t].d.is_empty() && let End::Go(x) = self.d.b[t].end && x != t && n < 50 { t = x; n += 1 } if t != s { match &mut self.d.b[k].end { End::Go(a) => *a = t, End::If(_, a, b) => { if *a == s { *a = t } if *b == s { *b = t } } End::Switch(_, v, d) => { for x in v { if x.1 == s { x.1 = t } } if *d == s { *d = t } } _ => {} } } } if let End::If(_, a, b) = self.d.b[k].end && a == b { self.d.b[k].end = End::Go(a) } }
        self.d.compact();
        let n = self.d.b.len(); let order = self.d.order(); self.rpo = vec![0; n]; for (i, k) in order.iter().enumerate() { self.rpo[*k] = i }
        let dom = self.d.doms(); let preds = self.d.preds();
        let dominates = |a: usize, mut b: usize| loop { if a == b { return true } if b == 0 { return false } b = dom[b] };
        let back = |p: usize, k: usize| dominates(k, p);
        for k in 0..n { let l: Vec<usize> = preds[k].iter().copied().filter(|&p| back(p, k)).collect(); if l.is_empty() { continue } let mut s = HashSet::from_iter([k]); let mut w = l; while let Some(x) = w.pop() { if s.insert(x) { w.extend(&preds[x]) } } self.loops.insert(k, s); }
        let holds = |g: &HashMap<usize, HashSet<usize>>, y: usize| -> Vec<usize> { let mut v: Vec<usize> = g.iter().filter(|(_, s)| s.contains(&y)).map(|(h, _)| *h).collect(); v.sort_by_key(|h| std::cmp::Reverse(g[h].len())); v };
        // The place each loop goes on to: the way out furthest down that something else also reaches, or the last.
        let mut out: HashMap<usize, usize> = HashMap::default();
        for (h, s) in &self.loops { let ex: BTreeSet<usize> = s.iter().flat_map(|k| self.d.succ(*k)).filter(|t| !s.contains(t)).collect(); let quick = |k: usize| matches!(self.d.b[k].end, End::Ret(_) | End::Stop) && preds[k].len() == 1 && self.d.b[k].d.len() < 6; if let Some(b) = ex.iter().copied().filter(|&k| !quick(k) || ex.len() == 1).max_by_key(|&k| (preds[k].iter().filter(|p| !s.contains(p)).count() == 0 || dominates(*h, k), preds[k].iter().any(|p| p == h) , self.rpo[k])) && dominates(*h, b) { out.insert(*h, b); } }
        for y in 1..n {
            let fwd = preds[y].iter().filter(|&&p| !back(p, y)).count();
            let d = dom[y];
            let mine = holds(&self.loops, y);
            let left: Option<usize> = holds(&self.loops, d).into_iter().find(|h| !mine.contains(h));
            if let Some(h) = left && (fwd > 1 || out.get(&h) == Some(&y)) { self.after.entry(h).or_default().push(y); self.special.insert(y); }
            else if fwd > 1 { self.inner.entry(d).or_default().push(y); self.special.insert(y); }
        }
        let rpo = self.rpo.clone();
        for v in self.inner.values_mut().chain(self.after.values_mut()) { v.sort_by_key(|k| rpo[*k]) }
        let mut v = self.tree(0, None, &mut vec![]);
        polish(&mut v, true);
        v
    }
    fn tree(&mut self, x: usize, follow: Option<usize>, cx: &mut Vec<Cx>) -> Vec<N> {
        if !self.done.insert(x) { self.labels.insert(x); return vec![N::Goto(x)] }
        let mut o = vec![N::Label(x)];
        if self.loops.contains_key(&x) {
            let after = self.after.get(&x).cloned().unwrap_or_default();
            cx.push(Cx::Loop(x, after.first().copied().or(follow)));
            let body = self.inside(x, Some(x), cx);
            cx.pop();
            o.push(N::Loop(None, body));
            for (i, y) in after.iter().enumerate() { let f = after.get(i + 1).copied().or(follow); o.extend(self.tree(*y, f, cx)) }
        } else { o.extend(self.inside(x, follow, cx)) }
        o
    }
    fn inside(&mut self, x: usize, follow: Option<usize>, cx: &mut Vec<Cx>) -> Vec<N> {
        let mut o: Vec<N> = self.d.b[x].d.iter().cloned().map(N::S).collect();
        let mut joins = self.inner.get(&x).cloned().unwrap_or_default();
        match self.d.b[x].end.clone() {
            End::Go(t) => { let f = joins.first().copied().or(follow); o.extend(self.branch(t, f, cx)) }
            End::If(c, a, b) => { let f = joins.first().copied().or(follow); let y = self.branch(a, f, cx); let n = self.branch(b, f, cx); o.push(N::If(c, y, n)) }
            End::Switch(c, v, _) => {
                let mut ts: Vec<usize> = v.iter().map(|x| x.1).collect(); ts.sort_by_key(|k| self.rpo[*k]); ts.dedup();
                let preds = self.d.preds();
                let join = joins.iter().copied().find(|j| !ts.contains(j)).or_else(|| ts.last().copied().filter(|t| joins.contains(t) && preds[*t].iter().filter(|p| **p != x).count() > 1)).or(follow);
                // Cases that one place alone leads to, or that the one before runs into.
                let own: Vec<usize> = ts.iter().copied().filter(|t| Some(*t) != join && (joins.contains(t) || !self.special.contains(t))).collect();
                joins.retain(|j| !own.contains(j));
                cx.push(Cx::Switch(join));
                let mut cases = vec![];
                for (i, t) in ts.iter().enumerate() {
                    let vals: Vec<u64> = v.iter().filter(|x| x.1 == *t).map(|x| x.0).collect();
                    let next = ts[i + 1..].iter().copied().find(|n| own.contains(n));
                    if Some(*t) == join { cases.push((vals, vec![N::Break])); continue }
                    if !own.contains(t) { let mut b = self.branch(*t, None, cx); if b.is_empty() { b.push(N::Break) } cases.push((vals, b)); continue }
                    let mut b = self.tree(*t, next.filter(|n| preds[*n].iter().any(|p| *p != x)), cx);
                    if next.is_none() && !leaves(&b) { b.push(N::Break) }
                    cases.push((vals, b));
                }
                // A target only a case falls into must come right after it; the order above sees to that.
                cx.pop();
                if cases.iter().all(|c| leaves(&c.1)) && self.labels.is_empty() { cases.sort_by_key(|c| c.0[0]) }
                o.push(N::Switch(c, cases));
            }
            End::Ret(e) => o.push(N::Ret(e)), End::Stop => o.push(N::Stop), End::Lost(e) => o.push(N::Lost(e)),
        }
        for (i, y) in joins.iter().enumerate() { let f = joins.get(i + 1).copied().or(follow); o.extend(self.tree(*y, f, cx)) }
        o
    }
    fn branch(&mut self, t: usize, follow: Option<usize>, cx: &mut Vec<Cx>) -> Vec<N> {
        if Some(t) == follow { return vec![] }
        if let Some(Cx::Loop(h, _)) = cx.iter().rev().find(|c| matches!(c, Cx::Loop(..))) && *h == t { return vec![N::Continue] }
        match cx.last() { Some(Cx::Loop(_, Some(e))) | Some(Cx::Switch(Some(e))) if *e == t => return vec![N::Break], _ => {} }
        // Short ways out are clearer repeated than jumped to.
        if self.special.contains(&t) && let End::Ret(r) = &self.d.b[t].end && self.d.b[t].d.is_empty() { return vec![N::Ret(r.clone())] }
        if self.special.contains(&t) || self.done.contains(&t) || cx.iter().any(|c| matches!(c, Cx::Loop(h, _) if *h == t)) { self.labels.insert(t); return vec![N::Goto(t)] }
        self.tree(t, follow, cx)
    }
}
/// An offset is added up on its own, so that it wraps as a number does and a pointer may not.
fn op_shl(o: B) -> bool { o == B::Shl }
fn grp(i: String) -> String { if i.contains(" + ") || i.contains(" - ") { format!("({i})") } else { i } }
/// The C library functions some processors have as instructions.
fn lib_op(n: &str) -> bool { matches!(n, "sin" | "cos" | "tan" | "log2" | "exp2" | "atan2" | "fmod") }
fn flw(e: &E) -> Option<u8> { match e { E::Name(n, _) if lib_op(n) => Some(8), E::Bi(o, w, ..) if o.float() && !o.test() => Some(*w), E::Un(U::SF(w) | U::UF(w) | U::FF(w), ..) => Some(*w), E::Un(U::FSqrt | U::FAbs | U::FNeg | U::FFloor | U::FCeil | U::FTrunc | U::FNear | U::FAway, w, _) => Some(*w), E::Fma(w, _) => Some(*w), E::Sel(_, a, b) => flw(a).or(flw(b)), E::Un(U::Zx, 4, a) => flw(a), _ => None } }
/// Does control never run off the end?
fn leaves(v: &[N]) -> bool { match v.last() { Some(N::Ret(_) | N::Goto(_) | N::Break | N::Continue | N::Stop | N::Lost(_)) => true, Some(N::If(_, a, b)) => !a.is_empty() && !b.is_empty() && leaves(a) && leaves(b), Some(N::Loop(None, b)) => !breaks(b), _ => false } }
fn breaks(v: &[N]) -> bool { v.iter().any(|n| match n { N::Break => true, N::If(_, a, b) => breaks(a) || breaks(b), _ => false }) }
fn goes_on(v: &[N]) -> bool { v.iter().any(|n| match n { N::Continue => true, N::If(_, a, b) => goes_on(a) || goes_on(b), N::Switch(_, c) => c.iter().any(|x| goes_on(&x.1)), _ => false }) }
fn reads(e: &E, r: Reg) -> bool { e.has(&|x| *x == E::R(r)) }
fn d_reads(d: &D, r: Reg) -> bool { let mut y = false; let mut d = d.clone(); dec::each_d(&mut d, &mut |e| y |= reads(e, r)); y }
fn writes(v: &[N], r: Reg) -> bool { v.iter().any(|n| match n { N::S(D::Let(q, _) | D::Call(Some(q), ..)) => *q == r, N::If(_, a, b) => writes(a, r) || writes(b, r), N::Loop(_, b) | N::Do(b, _) => writes(b, r), N::For(i, _, s, b) => i.iter().any(|d| matches!(&**d, D::Let(q, _) if *q == r)) || matches!(&**s, D::Let(q, _) if *q == r) || writes(b, r), N::Switch(_, c) => c.iter().any(|x| writes(&x.1, r)), _ => false }) }
fn labels_in(v: &[N]) -> bool { let _ = v; false }
/// Make the usual shapes out of the plain ones.
fn polish(v: &mut Vec<N>, end: bool) {
    for n in v.iter_mut() { match n { N::If(_, a, b) => { polish(a, false); polish(b, false) } N::Loop(_, b) | N::Do(b, _) => polish(b, false), N::Switch(_, c) => for x in c { polish(&mut x.1, false) }, _ => {} } }
    // Labels between statements stay in place; everything else is judged without them.
    let mut i = 0;
    while i < v.len() {
        if let N::If(c, a, b) = &mut v[i] {
            if a.iter().all(|n| matches!(n, N::Label(_))) && a.is_empty() && !b.is_empty() { std::mem::swap(a, b); *c = not(c.clone()) }
            if a.is_empty() && b.is_empty() { let c = c.clone(); if c.has(&|e| matches!(e, E::Name(..))) { i += 1; continue } v.remove(i); continue }
            // The way out first, the rest after it.
            if !b.is_empty() && leaves(b) && (!leaves(a) || size(b) < size(a)) { std::mem::swap(a, b); *c = not(c.clone()) }
            if !b.is_empty() && leaves(a) { let rest = std::mem::take(b); let at = i + 1; v.splice(at..at, rest); }
        }
        i += 1;
    }
    let mut i = 0;
    while i < v.len() {
        if let N::Loop(None, b) = &mut v[i] {
            while b.last() == Some(&N::Continue) { b.pop(); }
            let first = b.iter().position(|n| !matches!(n, N::Label(_))).unwrap_or(0);
            // while (c)
            if let Some(N::If(c, a, e)) = b.get(first) && a[..] == [N::Break] && e.is_empty() && c.size() < 40 { let c = not(c.clone()); let mut b = std::mem::take(b); b.remove(first); v[i] = N::Loop(Some(c), b) }
            // do ... while (c)
            else if let Some(N::If(c, a, e)) = b.last() && a[..] == [N::Break] && e.is_empty() && !goes_on(&b[..b.len() - 1]) { let c = not(c.clone()); let mut b = std::mem::take(b); b.pop(); v[i] = N::Do(b, c) }
            else if let Some(N::Break) = b.last() && let Some(N::If(c, a, e)) = b.len().checked_sub(2).map(|k| &b[k]) && a[..] == [N::Continue] && e.is_empty() && !goes_on(&b[..b.len() - 2]) { let c = c.clone(); let mut b = std::mem::take(b); b.pop(); b.pop(); v[i] = N::Do(b, c) }
        }
        i += 1;
    }
    // for (init; test; step)
    let mut i = 0;
    while i < v.len() {
        let (test, body) = match &v[i] { N::Loop(Some(c), b) => (c.clone(), b.clone()), N::Do(b, c) => (c.clone(), b.clone()), _ => { i += 1; continue } };
        let is_do = matches!(v[i], N::Do(..));
        // The step may be followed by other steps; take the last one the test looks at.
        let at = (0..body.len()).rev().take_while(|&k| matches!(body[k], N::S(D::Let(..)))).find(|&k| if let N::S(D::Let(r, e)) = &body[k] { reads(&test, *r) && reads(e, *r) && !body[k + 1..].iter().any(|n| matches!(n, N::S(d) if d_reads(d, *r))) } else { false });
        let Some(at) = at else { i += 1; continue };
        let N::S(D::Let(r, step)) = body[at].clone() else { i += 1; continue };
        if goes_on(&body) || writes(&body[..at], r) || writes(&body[at + 1..], r) || step.size() > 12 { i += 1; continue }
        // Its first value, set just before.
        let mut j = i; let mut init = None;
        while j > 0 { j -= 1; match &v[j] { N::S(D::Let(q, e)) if *q == r => { init = Some((j, e.clone())); break } N::S(d @ D::Let(..)) if !d_reads(d, r) => {} N::Label(_) if false => {} _ => break } }
        if let Some((j, e)) = &init { let mut bad = false; for n in &v[j + 1..i] { if let N::S(D::Let(q, _)) = n && reads(e, *q) { bad = true } } if bad { init = None } }
        if is_do {
            // Safe only when the test is known to hold the first time round.
            let Some((j, e)) = &init else { i += 1; continue };
            let mut c = dec::subst(&test, &mut |x| (*x == E::R(r)).then(|| e.clone())); for n in v[..i].iter().rev() { if let N::S(D::Let(q, e)) = n { if reads(&c, *q) && *q != r { c = dec::subst(&c, &mut |x| (*x == E::R(*q)).then(|| e.clone())) } } else { break } }
            let _ = j; if simp(&c) != E::K(1) { i += 1; continue }
        }
        let mut b = body; b.remove(at);
        let first = init.map(|(j, e)| { v.remove(j); i -= 1; Box::new(D::Let(r, e)) });
        v[i] = N::For(first, test, Box::new(D::Let(r, step)), b);
        i += 1;
    }
    // if (test the first time) do ... while (test): the guard is the loop's own test.
    for n in v.iter_mut() {
        let N::If(c, a, b) = n else { continue }; if !b.is_empty() { continue }
        let Some(k) = a.iter().position(|n| matches!(n, N::Do(..))) else { continue };
        if !a[..k].iter().all(|n| matches!(n, N::S(D::Let(..)) | N::Label(_))) { continue }
        let N::Do(body, test) = a[k].clone() else { continue };
        if goes_on(&body) { continue }
        let mut t = test.clone(); for n in a[..k].iter().rev() { if let N::S(D::Let(q, e)) = n { t = dec::subst(&t, &mut |x| (*x == E::R(*q)).then(|| e.clone())) } }
        if simp(&t) != simp(c) { continue }
        // Statements before the loop must be harmless when it does not run.
        if !a[..k].iter().all(|n| match n { N::S(D::Let(_, e)) => !e.has(&|x| matches!(x, E::Ld(..))), _ => true }) || a.len() > k + 1 && !a[k + 1..].is_empty() { continue }
        if a[..k].iter().any(|n| matches!(n, N::Label(_))) && labels_in(a) { continue }
        let mut w = a[..k].to_vec(); w.push(N::Loop(Some(test), body)); polish_for(&mut w);
        *n = N::If(E::K(1), w, vec![]);
    }
    if end { while v.last() == Some(&N::Ret(None)) { v.pop(); } }
    let mut i = 0; while i < v.len() { if let N::If(E::K(1), a, _) = &mut v[i] { let a = std::mem::take(a); v.splice(i..=i, a); } else { i += 1 } }
}
fn polish_for(w: &mut Vec<N>) { polish(w, false) }
fn size(v: &[N]) -> usize { v.iter().map(|n| match n { N::If(_, a, b) => 1 + size(a) + size(b), N::Loop(_, b) | N::Do(b, _) | N::For(_, _, _, b) => 2 + size(b), N::Switch(_, c) => 2 + c.iter().map(|x| 1 + size(&x.1)).sum::<usize>(), N::Label(_) => 0, _ => 1 }).sum() }
pub fn clean(s: &str) -> String { let t: String = s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect(); if t.is_empty() || t.starts_with(|c: char| c.is_ascii_digit()) { format!("_{t}") } else { t } }

// Writing C ---------------------------------------------------------------------------------------------
type X = (String, u8, Ty);
fn par(x: &str, p: u8, max: u8) -> String { if p > max { format!("({x})") } else { x.to_string() } }
fn num(v: u64, w: u8, signed: bool) -> String {
    let v = v & mask(w);
    if signed && sx(v, w) < 0 { let m = sx(v, w); if m == i64::MIN { return "INT64_MIN".into() } if w <= 4 && m == i32::MIN as i64 { return "INT32_MIN".into() } return format!("-{}", num(m.unsigned_abs(), 8, true)) }
    let round = v.is_power_of_two() && v > 64 || v > 9 && (v + 1).is_power_of_two() && v > 100;
    let s = if v < 10_000 && !(round && v > 1024) { v.to_string() } else { format!("{v:#x}") };
    if v > 0x7fff_ffff && signed || v > u32::MAX as u64 { s + if signed { "LL" } else { "ULL" } } else if v > 0x7fff_ffff { s + "u" } else { s }
}
fn ch(v: u64) -> Option<String> { let c = v as u8 as char; (v < 127).then_some(())?; Some(match c { '\n' => "'\\n'".into(), '\t' => "'\\t'".into(), '\r' => "'\\r'".into(), '\'' => "'\\''".into(), '\\' => "'\\\\'".into(), c if (' '..='~').contains(&c) => format!("'{c}'"), _ => return None }) }
fn quote(s: &str) -> String { let mut o = String::from("\""); let mut hex = false; for c in s.chars() { match c { '"' => o.push_str("\\\""), '\\' => o.push_str("\\\\"), '\n' => o.push_str("\\n"), '\t' => o.push_str("\\t"), '\r' => o.push_str("\\r"), c if (' '..='~').contains(&c) => { if hex && c.is_ascii_hexdigit() { o.push_str("\"\"") } o.push(c); hex = false; continue } c => { let mut b = [0; 4]; for x in c.encode_utf8(&mut b).bytes() { let _ = write!(o, "\\x{x:02x}"); } hex = true; continue } } hex = false } o.push('"'); o }
fn flt(v: f64) -> String { if v.is_nan() { return "NAN".into() } if v.is_infinite() { return if v > 0.0 { "INFINITY" } else { "-INFINITY" }.into() } let s = format!("{v:?}"); s }
/// The header that declares a library function, and whether only with GNU's extensions on.
fn declared(n: &str) -> Option<(&'static str, bool)> {
    static T: std::sync::OnceLock<HashMap<&'static str, (&'static str, bool)>> = std::sync::OnceLock::new();
    T.get_or_init(|| include_str!("headers.txt").lines().flat_map(|l| { let mut w = l.split(' '); let h = w.next().unwrap(); w.map(move |n| (n.trim_start_matches('+'), (h, n.starts_with('+')))) }).collect()).get(n.trim_start_matches("__isoc99_").trim_start_matches("__isoc23_")).copied()
}
/// Variables of the C library: the header, whether only with GNU's extensions on, and whether they hold an address.
fn variable(n: &str) -> Option<(&'static str, bool, bool)> { Some(match n { "stdin" | "stdout" | "stderr" => ("stdio.h", false, true), "environ" => ("unistd.h", true, true), "optarg" => ("unistd.h", false, true), "optind" | "opterr" | "optopt" => ("unistd.h", false, false), "program_invocation_name" | "program_invocation_short_name" => ("errno.h", true, true), "timezone" | "daylight" => ("time.h", false, false), "tzname" => ("time.h", false, false), _ => return None }) }
fn header(n: &str) -> Option<&'static str> {
    if let Some(h) = declared(n) { return Some(h.0) }
    let n = n.trim_start_matches("__isoc99_").trim_start_matches("__isoc23_");
    Some(match n { _ if n.starts_with("str") && !n.starts_with("strto") && n != "strftime" || matches!(n, "memcpy" | "memmove" | "memset" | "memcmp" | "memchr" | "memrchr" | "memmem" | "mempcpy" | "stpcpy" | "memccpy") => "string.h", "malloc" | "calloc" | "realloc" | "free" | "exit" | "abort" | "atoi" | "atol" | "atoll" | "atof" | "strtol" | "strtoul" | "strtoll" | "strtoull" | "strtod" | "getenv" | "setenv" | "unsetenv" | "system" | "qsort" | "bsearch" | "abs" | "labs" | "rand" | "srand" | "atexit" | "random" | "srandom" | "mblen" | "mbtowc" | "wctomb" | "mbstowcs" | "wcstombs" | "putenv" | "mkstemp" | "mkdtemp" | "realpath" | "posix_memalign" | "aligned_alloc" | "arc4random" | "__ctype_get_mb_cur_max" => "stdlib.h",
        "printf" | "fprintf" | "sprintf" | "snprintf" | "puts" | "putchar" | "fputs" | "fputc" | "putc" | "fgets" | "fgetc" | "getc" | "getchar" | "ungetc" | "fopen" | "fclose" | "fread" | "fwrite" | "fflush" | "fseek" | "ftell" | "rewind" | "feof" | "ferror" | "perror" | "remove" | "rename" | "sscanf" | "fscanf" | "scanf" | "setvbuf" | "fileno" | "getline" | "vfprintf" | "vsnprintf" | "asprintf" | "fdopen" | "clearerr" | "getdelim" | "tmpfile" | "freopen" | "fseeko" | "ftello" | "vprintf" | "vsprintf" | "vasprintf" | "dprintf" | "popen" | "pclose" => "stdio.h",
        "tolower" | "toupper" | "isalpha" | "isdigit" | "isalnum" | "isspace" | "isupper" | "islower" | "isprint" | "ispunct" | "isxdigit" => "ctype.h",
        _ if dec::libc_text(n).is_some_and(|s| s.len() > 1 && s[1..].starts_with(['d', 'f'])) => "math.h",
        "close" | "read" | "write" | "access" | "unlink" | "getpid" | "sleep" | "dup" | "dup2" | "pipe" | "fork" | "chdir" | "rmdir" | "isatty" | "lseek" | "getuid" | "geteuid" | "usleep" | "_exit" | "sysconf" | "alarm" | "ttyname" | "getppid" | "getgid" | "getegid" | "setuid" | "setgid" | "gethostname" | "getcwd" | "readlink" | "symlink" | "link" | "ftruncate" | "truncate" | "fsync" | "execv" | "execve" | "execvp" | "getpgrp" | "setsid" | "getopt" | "sbrk" | "nice" | "pause" | "tcgetpgrp" | "tcsetpgrp" | "setpgid" | "getpgid" | "fdatasync" | "getdtablesize" | "sync" | "getlogin" | "chown" | "pread" | "pwrite" => "unistd.h", "open" | "fcntl" | "creat" => "fcntl.h", "__fdelt_chk" => "sys/select.h", _ => return None })
}
impl<'a> Gen<'a> {
    fn conv(&mut self, x: X, w: u8, sg: Option<bool>) -> X {
        let (s, p, t) = x;
        match t.k {
            Kd::Fl => { let h = if t.w == 4 { "float_bits" } else { "double_bits" }; self.helpers.insert(h.into()); return self.conv((format!("{h}({s})"), 1, int(t.w, false)), w, sg) }
            Kd::Ptr(_) => return self.conv((format!("(uintptr_t){}", par(&s, p, 2)), 2, int(self.z, false)), w, sg),
            Kd::Bool => return (s, p, Ty { w, s: sg.unwrap_or(true), sx: false, k: Kd::Bool }),
            Kd::Int => {}
        }
        let cast = |s: &str, p: u8, w: u8, sg: bool| (format!("({}){}", tyname(int(w, sg)), par(s, p, 2)), 2, int(w, sg));
        if t.w > w { return cast(&s, p, w, sg.unwrap_or(false)) }
        if t.w == w { return if sg.is_none_or(|g| g == t.s) { (s, p, Ty { sx: false, ..t }) } else { cast(&s, p, w, sg.unwrap()) } }
        if t.sx { return if w <= 4 && sg != Some(false) { (s, p, int(w, true)) } else { cast(&s, p, w, sg.unwrap_or(true)) } }
        if t.s { let (s, p, _) = cast(&s, p, t.w, false); return if w <= 4 { (s, p, int(w, true)) } else { cast(&s, p, w, sg.unwrap_or(false)) } }
        if w <= 4 { (s, p, int(w, true)) } else { cast(&s, p, w, sg.unwrap_or(false)) }
    }
    fn get(&mut self, e: &E, w: u8, sg: Option<bool>) -> X { if let E::K(v) = e && !self.addr(*v & mask(w)) { let s = sg.unwrap_or(sx(*v, w) >= 0 && *v & mask(w) <= i32::MAX as u64); let t = num(*v, w, s); let p = if t.starts_with('-') { 2 } else { 1 }; return (t, p, int(w, s)) } let x = self.ex(e); self.conv(x, w, sg) }
    /// Both sides of an operation at width `w`, leaving out casts C does by itself.
    fn pair(&mut self, a: &E, b: &E, w: u8, sg: Option<bool>) -> (X, X) {
        let (x, y) = (self.raw(a), self.raw(b));
        let flat = |t: Ty| matches!(t.k, Kd::Int) && t.w < w && !t.s && !t.sx || t.k == Kd::Bool;
        let own = |t: Ty| t.k == Kd::Int && t.w == w && !t.sx;
        let sg = sg.or_else(|| if w >= 4 { match (&x, &y) { (Some(x), Some(y)) if own(x.2) && own(y.2) && x.2.s != y.2.s => Some(false), _ => None } } else { None });
        let side = |g: &mut Self, me: Option<X>, e: &E, other: &Option<X>| -> X { match me { None => { let s = sg.or(match other { Some(o) if own(o.2) => Some(o.2.s), _ => None }); let E::K(v) = e else { unreachable!() }; let s = s.unwrap_or(sx(*v, w) >= 0 && *v & mask(w) <= i32::MAX as u64); let t = num(*v, w, s); let p = if t.starts_with('-') { 2 } else { 1 }; (t, p, int(w, s)) } Some(x) => { if flat(x.2) && other.as_ref().is_some_and(|o| own(o.2) && sg.is_none_or(|s| s == o.2.s)) { return (x.0, x.1, int(w, other.as_ref().unwrap().2.s)) } g.conv(x, w, sg) } } };
        let a2 = side(self, x.clone(), a, &y); let b2 = side(self, y, b, &x);
        (a2, b2)
    }
    /// None for a plain number, which can take any type.
    fn raw(&mut self, e: &E) -> Option<X> { if let E::K(v) = e && !self.addr(*v) { None } else { Some(self.ex(e)) } }
    fn bin(&mut self, op: &str, p: u8, a: &E, b: &E, w: u8, sg: Option<bool>) -> X {
        let (x, y) = self.pair(a, b, w, sg);
        let (x, y) = if matches!(op, "+" | "-" | "*") { (self.tight(a, x, w), self.tight(b, y, w)) } else { (x, y) };
        // Two small operands of a 64-bit sum would be added in 32 bits.
        let thin = |x: &X, e: &E| x.2.k == Kd::Bool || matches!(e, E::K(v) if *v <= u32::MAX as u64);
        let x = if w == 8 && matches!(op, "+" | "-" | "*") && thin(&x, a) && thin(&y, b) { (format!("(uint64_t){}", par(&x.0, x.1, 2)), 2, int(8, false)) } else { x };
        let s = format!("{} {op} {}", par(&x.0, x.1, p), par(&y.0, y.1, p - 1));
        // Below int width, C works in int; cut the result back.
        if w < 4 && !matches!(op, "&" | "|" | "^" | "/" | "%") { return (format!("(uint{}_t)({s})", w * 8), 2, int(w, false)) }
        let signed = x.2.s && y.2.s && w >= 4;
        (s, p, int(w, signed))
    }
    /// `wide & 0x100` is a 64-bit value to C even where only 32 bits matter: say so before arithmetic that must wrap.
    fn tight(&mut self, e: &E, x: X, w: u8) -> X { if w == 4 && let E::Bi(B::And, _, a, b) = e && matches!(**b, E::K(_)) && x.1 > 2 && self.ex(a).2.w == 8 { (format!("(uint32_t){}", par(&x.0, x.1, 2)), 2, int(4, false)) } else { x } }
    fn help(&mut self, n: &str, a: Vec<String>, t: Ty) -> X { self.helpers.insert(n.into()); (format!("{n}({})", a.join(", ")), 1, t) }
    fn ex(&mut self, e: &E) -> X {
        if let Some(s) = self.held(e) { return (format!("(uint{}_t){s}", self.z as u32 * 8), 2, int(self.z, false)) }
        let b1 = Ty { w: 4, s: true, sx: false, k: Kd::Bool };
        match e {
            E::K(v) => { if self.addr(*v) { let (s, p, n) = self.ptr(e); return (s, p, Ty { w: self.z, s: false, sx: false, k: Kd::Ptr(n.unwrap_or(1)) }) } let w = if *v <= u32::MAX as u64 { 4 } else { 8 }; let s = *v <= i32::MAX as u64; (num(*v, w, s), 1, int(w, s)) }
            E::R(r) if *r == SP0 => { let (s, p, _) = self.ptr(e); (s, p, Ty { w: self.z, s: false, sx: false, k: Kd::Ptr(1) }) }
            E::R(r) => { let v = &self.v[r]; (v.name.clone(), 1, v.ty) }
            E::Ld(a, w) => { let (s, p) = self.lv(a, *w, false); (s, p, int(*w, false)) }
            E::Un(o, w, a) => match o {
                U::Zx => { if *w == 4 && flw(a) == Some(4) { let s = self.fx(a, 4); return (s.0, s.1, Ty { w: 4, s: true, sx: false, k: Kd::Fl }) } self.get(a, *w, Some(false)).pipe(|x| if x.2.k == Kd::Bool { (x.0, x.1, b1) } else { x }) }
                U::Sx => { let x = self.get(a, *w, Some(true)); (x.0, x.1, Ty { sx: true, ..int(*w, true) }) }
                U::Neg | U::Not => { let x = self.get(a, *w, if *w >= 4 { None } else { Some(false) }); let x = self.tight(a, x, *w); let x = if x.2.k == Kd::Bool && *w == 8 { (format!("(uint64_t){}", par(&x.0, x.1, 2)), 2, int(8, false)) } else { x }; let s = format!("{}{}", if *o == U::Neg { "-" } else { "~" }, par(&x.0, x.1, 2)); if *w < 4 { (format!("(uint{}_t){s}", w * 8), 2, int(*w, false)) } else { (s, 2, int(*w, x.2.s)) } }
                U::Clz | U::Ctz | U::Pop | U::Clo => { let x = self.get(a, *w, Some(false)); let n = match o { U::Clz => "leading_zeros", U::Ctz => "trailing_zeros", U::Pop => "count_ones", _ => "leading_ones" }; let n = format!("{n}{}", w * 8); let x = self.help(&n, vec![x.0], b1); (x.0, x.1, Ty { k: Kd::Bool, ..b1 }) }
                U::Bswap | U::Rbit => { let x = self.get(a, *w, Some(false)); let n = format!("{}{}", if *o == U::Bswap { "swap_bytes" } else { "reverse_bits" }, w * 8); self.help(&n, vec![x.0], int(*w, false)) }
                U::FS(n) | U::FU(n) | U::FX(n) => { let s = matches!(o, U::FS(_) | U::FX(_)); let x = self.fx(a, *w); (format!("({}){}", tyname(int(*n, s)), par(&x.0, x.1, 2)), 2, int(*n, s)) }
                _ => { let w = flw(e).unwrap_or(8); let x = self.fx(e, w); (x.0, x.1, Ty { w, s: true, sx: false, k: Kd::Fl }) }
            },
            E::Bi(o, w, a, b) => {
                let (w, bits) = (*w, *w as u32 * 8);
                if o.float() { return match o { B::FEq | B::FLt | B::FLe => { let (x, y) = (self.fx(a, w), self.fx(b, w)); let (op, p) = match o { B::FEq => ("==", 7), B::FLt => ("<", 6), _ => ("<=", 6) }; (format!("{} {op} {}", par(&x.0, x.1, 5), par(&y.0, y.1, 5)), p, b1) } B::FUno => { let (x, y) = (self.fx(a, w), self.fx(b, w)); self.headers.insert("math.h"); (if a == b { format!("isnan({})", x.0) } else { format!("isunordered({}, {})", x.0, y.0) }, 1, b1) } _ => { let x = self.fx(e, w); (x.0, x.1, Ty { w, s: true, sx: false, k: Kd::Fl }) } } }
                match o {
                    B::Add if w == self.z && self.pointy(e) => { let (s, p, n) = self.ptr(e); (s, p, Ty { w: self.z, s: false, sx: false, k: Kd::Ptr(n.unwrap_or(1)) }) }
                    B::Add => { if let E::K(k) = **b && sx(k, w) < 0 && sx(k, w) > -0x1000_0000 && !self.addr(k) { return self.bin("-", 4, a, &E::K(sx(k, w).unsigned_abs()), w, None) } if let E::Bi(B::Sub, w2, x, y) = &**a && *w2 == w && !matches!(**b, E::K(_)) { let _ = (x, y); } self.bin("+", 4, a, b, w, None) }
                    B::Sub => self.bin("-", 4, a, b, w, None), B::Mul => self.bin("*", 3, a, b, w, None),
                    B::DivU => self.bin("/", 3, a, b, w, Some(false)), B::RemU => self.bin("%", 3, a, b, w, Some(false)), B::DivS | B::RemS => { let (x, y) = self.pair(a, b, w, Some(true)); let s = format!("{} {} {}", par(&x.0, x.1, 3), if *o == B::DivS { "/" } else { "%" }, par(&y.0, y.1, 2)); if w < 4 { (format!("(int{bits}_t)({s})"), 2, int(w, true)) } else { (s, 3, int(w, true)) } }
                    B::And | B::Or if truth(a) && truth(b) => { let and = *o == B::And; let (x, y) = (self.cond(a), self.cond(b)); let p = if and { 11 } else { 12 }; (format!("{} {} {}", par(&x.0, x.1, p), if and { "&&" } else { "||" }, par(&y.0, y.1, p)), p, b1) }
                    B::And | B::Or | B::Xor => { let (op, p) = match o { B::And => ("&", 8), B::Or => ("|", 10), _ => ("^", 9) }; let hex = |e: &E| if let E::K(v) = e { Some(if *v < 10 { v.to_string() } else { format!("{:#x}{}", v & mask(w), if v & mask(w) > u32::MAX as u64 { "ULL" } else { "" }) }) } else { None };
                        if let Some(h) = hex(b) { let x = self.ex(a); let small = b.known().unwrap() & mask(w) <= i32::MAX as u64; let x = if x.2.k == Kd::Int && (x.2.w >= w && *o == B::And && (small || !x.2.s) || x.2.w == w && !x.2.sx) { x } else { self.conv(x, w, None) }; let t = if *o == B::And { let kw = [1u8, 2, 4, 8].into_iter().find(|n| b.known().unwrap() & mask(w) <= mask(*n)).unwrap(); int(w.min(4.max(kw)), x.2.s && small && w <= 4) } else { int(w, x.2.s && (small || w == 8 && b.known().unwrap() & mask(w) <= i64::MAX as u64)) }; return (format!("{} {op} {h}", par(&x.0, x.1, p)), p, t) }
                        self.bin(op, p, a, b, w, if w < 4 { Some(false) } else { None }) }
                    // C leaves a shift by the full width or more undefined; here it gives zero.
                    B::Shl | B::Shr | B::Sar if self.over(b, w) => {
                        let sar = *o == B::Sar; let top = self.most(b, 0).unwrap_or(u64::MAX).min(crate::tidy::may(b));
                        // Only the lowest byte of the count matters.
                        let low = un(U::Zx, 1, (**b).clone()); let b = if top > 255 { &low } else { &**b }; let sign = if op_shl(*o) { "<<" } else { ">>" }; let y = self.get(b, 4, None);
                        if w <= 4 && top < 64 { let x = self.get(a, w, Some(sar)); return (format!("({}int{bits}_t)(({}int64_t){} {sign} {})", if sar { "" } else { "u" }, if sar { "" } else { "u" }, par(&x.0, x.1, 2), par(&y.0, y.1, 4)), 2, int(w, sar)) }
                        let x = self.get(a, w, Some(sar)); let x = if w == 8 && x.2.k == Kd::Bool { (format!("(uint64_t){}", par(&x.0, x.1, 2)), 2, int(8, false)) } else { x }; let z = self.get(b, 8, Some(false));
                        (format!("({} < {bits} ? {} {sign} {} : {})", par(&z.0, z.1, 5), par(&x.0, x.1, 5), par(&y.0, y.1, 4), if sar { format!("{} >> {}", par(&x.0, x.1, 5), bits - 1) } else { "0".into() }), 1, int(w.max(4), sar)) }
                    // Something narrower than int is an int to C: shifted into the top bit, it would turn negative.
                    B::Shl if w == 4 && self.width(a) < 4 && b.known().is_none_or(|k| self.width(a) as u64 * 8 + k > 31) && !matches!(**a, E::K(_)) => { let x = self.get(a, 4, Some(false)); let x = if x.0.starts_with("(uint32_t)") { x } else { (format!("(uint32_t){}", par(&x.0, x.1, 2)), 2, int(4, false)) }; let y = self.get(b, 4, None); (format!("{} << {}", par(&x.0, x.1, 5), par(&y.0, y.1, 4)), 5, int(4, false)) }
                    B::Shl | B::Shr | B::Sar => { let x = self.get(a, w, Some(*o == B::Sar)); let x = self.tight(a, x, w); let x = if w == 8 && (x.2.k == Kd::Bool || matches!(&**a, E::K(v) if *v <= i32::MAX as u64)) { (format!("(uint64_t){}", par(&x.0, x.1, 2)), 2, int(8, false)) } else { x }; let y = self.get(b, 4, None); let s = format!("{} {} {}", par(&x.0, x.1, 5), if *o == B::Shl { "<<" } else { ">>" }, par(&y.0, y.1, 4)); if w < 4 && *o == B::Shl { (format!("(uint{bits}_t)({s})"), 2, int(w, false)) } else { (s, 5, int(w, *o == B::Sar)) } }
                    B::Ror => { let (x, y) = (self.get(a, w, Some(false)), self.get(b, 4, None)); if let E::K(n) = **b && n > bits as u64 / 2 { return self.help(&format!("rotl{bits}"), vec![x.0, (bits as u64 - n).to_string()], int(w, false)) } self.help(&format!("rotr{bits}"), vec![x.0, y.0], int(w, false)) }
                    B::MulHU | B::MulHS if w < 8 => { let s = *o == B::MulHS; let (x, y) = (self.get(a, w, Some(s)), self.get(b, w, Some(s))); let c = if s { "" } else { "u" }; (format!("({c}int{bits}_t)(({c}int64_t){} * {} >> {bits})", par(&x.0, x.1, 2), par(&y.0, y.1, 2)), 2, int(w, s)) }
                    B::MulHU | B::MulHS | B::MulHSU => { let (x, y) = (self.get(a, w, Some(*o != B::MulHU)), self.get(b, w, Some(*o == B::MulHS))); self.help(match o { B::MulHU => "mulhi_u64", B::MulHS => "mulhi_s64", _ => "mulhi_su64" }, vec![x.0, y.0], int(8, false)) }
                    _ => {
                        let (op, p, sg) = match o { B::Eq => ("==", 7, None), B::Ne => ("!=", 7, None), B::LtS => ("<", 6, Some(true)), B::LeS => ("<=", 6, Some(true)), B::LtU => ("<", 6, Some(false)), _ => ("<=", 6, Some(false)) };
                        if matches!(o, B::Eq) && truth(a) && **b == E::K(0) { let x = self.cond(a); return if let Some(f) = x.0.find(" == ").filter(|_| x.1 == 7 && x.0.matches(" == ").count() == 1 && !x.0.contains(['&', '|', '?'])) { (format!("{} != {}", &x.0[..f], &x.0[f + 4..]), 7, b1) } else { (format!("!{}", par(&x.0, x.1, 2)), 2, b1) } }
                        // Constants read better on the right.
                        let (a, b, op) = if matches!(**a, E::K(k) if !self.addr(k)) { (b, a, match op { "<" => ">", "<=" => ">=", o => o }) } else { (a, b, op) };
                        if w == self.z && let (Some(x), Some(y)) = (self.pt(a), self.pt(b)) && x.2 == y.2 { return (format!("{} {op} {}", par(&x.0, x.1, 5), par(&y.0, y.1, 5)), p, b1) }
                        if **b == E::K(0) && sg.is_none() && let Some(x) = self.pt(a) { return (format!("{} {op} NULL", par(&x.0, x.1, p)), p, b1) }
                        if sg.is_none() && let E::K(k) = **b && (w == 1 || self.width(a) == 1) && k > 31 && let Some(c) = ch(k) { let x = self.get(a, 1, Some(false)); return (format!("{} {op} {c}", par(&x.0, x.1, p)), p, b1) }
                        let sg = if sg.is_none() && w < 4 { Some(false) } else { sg };
                        let (x, y) = self.pair(a, b, w, sg);
                        (format!("{} {op} {}", par(&x.0, x.1, 5), par(&y.0, y.1, 5)), p, b1)
                    }
                }
            }
            E::Sel(c, a, b) => {
                if let Some(w) = flw(e) { let x = self.fx(e, w); return (x.0, x.1, Ty { w, s: true, sx: false, k: Kd::Fl }) }
                let c = self.cond(c);
                if let (Some(x), Some(y)) = (self.pt(a), self.pt(b)) && x.2 == y.2 { return (format!("{} ? {} : {}", par(&c.0, c.1, 12), par(&x.0, x.1, 13), par(&y.0, y.1, 13)), 13, Ty { w: self.z, s: false, sx: false, k: Kd::Ptr(x.2) }) }
                if truth(a) && truth(b) { let (x, y) = (self.cond(a), self.cond(b)); return (format!("{} ? {} : {}", par(&c.0, c.1, 12), par(&x.0, x.1, 13), par(&y.0, y.1, 13)), 13, b1) }
                let w = self.width(a).max(self.width(b)).max(4); let (x, y) = self.pair(a, b, w, None);
                (format!("{} ? {} : {}", par(&c.0, c.1, 12), par(&x.0, x.1, 13), par(&y.0, y.1, 13)), 13, int(w, x.2.s && y.2.s))
            }
            E::Fma(w, _) => { let x = self.fx(e, *w); (x.0, x.1, Ty { w: *w, s: true, sx: false, k: Kd::Fl }) }
            E::Div2(s, rem, w, x) => { let a: Vec<String> = x.iter().map(|q| self.get(q, *w, Some(false)).0).collect(); let n = format!("{}_{}{}", if *rem { "rem_wide" } else { "div_wide" }, if *s { "s" } else { "u" }, w * 8); self.help(&n, a, int(*w, false)) }
            E::Of(c, l) => { let a: Vec<String> = [&l.a, &l.b, &l.c].iter().map(|q| self.get(q, l.w, Some(false)).0).collect(); let n = format!("flag_{:?}_{:?}{}", c, l.op, l.w * 8).to_lowercase(); self.bodies.insert(n.clone(), flag_c(&n, *c, l.op, l.w)); (format!("{n}({})", a.join(", ")), 1, b1) }
            E::Cc(..) => { self.d.lost.push("a condition of unknown origin".into()); ("0 /* unknown */".into(), 1, b1) }
            E::Name(n, _) if lib_op(n) => { let x = self.fx(e, 8); (x.0, x.1, Ty { w: 8, s: true, sx: false, k: Kd::Fl }) }
            E::Name(n, v) => {
                if n == "undef" { return ("0 /* undefined */".into(), 1, int(self.z, false)) }
                if let Some(x) = n.strip_prefix("addr:") { return (format!("(uint{}_t){}", self.z as u32 * 8, self.outside(x)), 2, int(self.z, false)) }
                if let Some(r) = n.strip_prefix("old_") { self.d.lost.push(format!("the value register {r} had on entry")); return (n.clone(), 1, int(self.z, false)) }
                let a: Vec<String> = v.iter().map(|q| self.get(q, 8, Some(false)).0).collect();
                if let Some(id) = n.strip_prefix("vec#") { let (i, h) = id.split_once('.').unwrap(); let o = self.d.vops[i.parse::<usize>().unwrap()].clone(); let (name, args) = lanes(&o, h == "1"); let a: Vec<String> = args.iter().map(|k| a[*k].clone()).collect(); match vec_c(&o, h == "1", &name) { Some(b) => { self.bodies.insert(name.clone(), b); } None => self.d.lost.push(format!("vector operation {:?}", o.op)) } return (format!("{name}({})", a.join(", ")), 1, int(8, false)) }
                let t = if n.starts_with("crc32") { int(4, false) } else { int(8, false) };
                self.help(&n.clone(), a, t)
            }
        }
    }
    /// The expression as a pointer, if it plainly is one.
    fn pt(&mut self, e: &E) -> Option<(String, u8, u8)> { match e { E::R(r) if *r != SP0 => if let Kd::Ptr(n) = self.v[r].ty.k { Some((self.v[r].name.clone(), 1, n)) } else { None }, E::Bi(B::Add, w, ..) if *w == self.z && self.pointy(e) => { let (s, p, n) = self.ptr(e); n.map(|n| (s, p, n)) } _ => None } }
    fn pointy(&self, e: &E) -> bool { let (mut t, mut c) = (vec![], 0); terms(e, self.z, &mut t, &mut c); t.contains(&E::R(SP0)) || t.iter().any(|x| matches!(x, E::R(r) if matches!(self.v.get(r).map(|v| v.ty.k), Some(Kd::Ptr(_))))) || c > 0xff && self.objs.contains_key(&(c as u64)) }
    fn cond(&mut self, e: &E) -> (String, u8) { if truth(e) && !matches!(e, E::R(_)) { let x = self.ex(e); return (x.0, x.1) } match e { E::Bi(B::Ne, _, a, b) if **b == E::K(0) => self.cond(a), _ => { let x = self.ex(e); if x.2.k == Kd::Fl { let x = self.conv(x, 8, None); return (x.0, x.1) } (x.0, x.1) } } }
    fn fx(&mut self, e: &E, w: u8) -> (String, u8) {
        let f = |g: &mut Self, n: &str| { g.headers.insert("math.h"); if w == 4 { format!("{n}f") } else { n.to_string() } };
        match e {
            E::K(v) => { let v = if w == 4 { f32::from_bits(*v as u32) as f64 } else { f64::from_bits(*v) }; let s = if w == 4 { let s = format!("{:?}", v as f32); if s.contains("NaN") || s.contains("inf") { flt(v) } else { s + "f" } } else { flt(v) }; if s.contains("N") { self.headers.insert("math.h"); } let p = if s.starts_with('-') { 2 } else { 1 }; (s, p) }
            E::R(r) if *r != SP0 && self.v[r].ty.k == Kd::Fl && self.v[r].ty.w == w => (self.v[r].name.clone(), 1),
            E::Ld(a, n) if *n == w => self.lv(a, w, true),
            E::Un(U::Zx, 4, a) if w == 4 => self.fx(a, 4),
            E::Un(o, n, a) => match o {
                U::SF(m) | U::UF(m) if *m == w => { let x = self.get(a, *n, Some(matches!(o, U::SF(_)))); (format!("({}){}", if w == 4 { "float" } else { "double" }, par(&x.0, x.1, 2)), 2) }
                U::FF(m) if *m == w => { let x = self.fx(a, *n); (format!("({}){}", if w == 4 { "float" } else { "double" }, par(&x.0, x.1, 2)), 2) }
                U::FNeg => { let x = self.fx(a, w); (format!("-{}", par(&x.0, x.1, 2)), 2) }
                U::FSqrt | U::FAbs | U::FFloor | U::FCeil | U::FTrunc | U::FNear | U::FAway => { let x = self.fx(a, w); let n = f(self, match o { U::FSqrt => "sqrt", U::FAbs => "fabs", U::FFloor => "floor", U::FCeil => "ceil", U::FTrunc => "trunc", U::FNear => "nearbyint", _ => "round" }); (format!("{n}({})", x.0), 1) }
                _ => self.bits_as(e, w),
            },
            E::Bi(o, n, a, b) if o.float() && !o.test() && *n == w => {
                let (x, y) = (self.fx(a, w), self.fx(b, w));
                match o { B::FAdd => (format!("{} + {}", par(&x.0, x.1, 4), par(&y.0, y.1, 3)), 4), B::FSub => (format!("{} - {}", par(&x.0, x.1, 4), par(&y.0, y.1, 3)), 4), B::FMul => (format!("{} * {}", par(&x.0, x.1, 3), par(&y.0, y.1, 2)), 3), B::FDiv => (format!("{} / {}", par(&x.0, x.1, 3), par(&y.0, y.1, 2)), 3),
                    B::FMinX | B::FMaxX => (format!("{} {} {} ? {} : {}", par(&x.0, x.1, 5), if *o == B::FMinX { "<" } else { ">" }, par(&y.0, y.1, 5), par(&x.0, x.1, 12), par(&y.0, y.1, 13)), 13),
                    B::FSgn(0) => { let n = f(self, "copysign"); (format!("{n}({}, {})", x.0, y.0), 1) } B::FSgn(1) => { let n = f(self, "copysign"); (format!("{n}({}, -{})", x.0, par(&y.0, y.1, 2)), 1) } B::FSgn(_) => { let n = f(self, "copysign"); (format!("(signbit({}) ? -{} : {})", y.0, par(&x.0, x.1, 2), x.0), { let _ = n; 1 }) }
                    B::FMin | B::FMinN => { let n = f(self, "fmin"); (format!("{n}({}, {})", x.0, y.0), 1) } _ => { let n = f(self, "fmax"); (format!("{n}({}, {})", x.0, y.0), 1) } }
            }
            E::Name(n, x) if w == 8 && lib_op(n) => { let a: Vec<String> = x.iter().map(|q| self.fx(q, 8).0).collect(); self.headers.insert("math.h"); (format!("{n}({})", a.join(", ")), 1) }
            E::Fma(n, x) if *n == w => { let a: Vec<String> = x.iter().map(|q| self.fx(q, w).0).collect(); let n = f(self, "fma"); (format!("{n}({})", a.join(", ")), 1) }
            E::Sel(c, a, b) => { let c = self.cond(c); let (x, y) = (self.fx(a, w), self.fx(b, w)); (format!("{} ? {} : {}", par(&c.0, c.1, 12), par(&x.0, x.1, 13), par(&y.0, y.1, 13)), 13) }
            _ => self.bits_as(e, w),
        }
    }
    /// The piece of the frame an address belongs to, or the next one up when an index starts below it.
    fn buf(&self, c: i64) -> Option<dec::Buf> { let v = &self.d.bufs; v.iter().find(|b| c >= b.at && c < b.at + b.len.max(1)).or_else(|| v.iter().filter(|b| b.at > c && b.at <= c + 16).min_by_key(|b| b.at)).or_else(|| v.iter().filter(|b| b.at <= c).max_by_key(|b| b.at)).cloned() }
    /// A place in the stack frame by name. One that belongs to no known variable is said out loud.
    fn spot(&mut self, b: Option<dec::Buf>, c: i64) -> (String, i64) { match b.or_else(|| { self.d.lost.push("a place in the stack frame no variable explains".into()); self.d.bufs.iter().min_by_key(|b| (b.at - c).abs()).cloned() }) { Some(b) => (bufname(b.at), c - b.at), None => ("NULL".into(), c) } }
    fn bits_as(&mut self, e: &E, w: u8) -> (String, u8) { let x = self.get(e, w, Some(false)); let h = if w == 4 { "bits_float" } else { "bits_double" }; self.helpers.insert(h.into()); (format!("{h}({})", x.0), 1) }
    /// Type of the elements of a piece of the program's data; None when it is one plain variable.
    /// The named thing with a known size that this address lies inside of.
    fn holder(&self, a: u64) -> Option<u64> { if self.syms.contains_key(&a) { return None } let i = self.marks.partition_point(|m| *m <= a); let b = *self.marks.get(i.checked_sub(1)?)?; let n = self.syms.get(&b)?.1; (a - b < n && !self.e.is_code(b)).then_some(b) }
    /// Pieces of data that overlap, as when one store fills two variables, are one table.
    fn cluster(&mut self) {
        // A place inside something that has a name and a size is said in terms of that.
        for a in self.objs.keys().copied().collect::<Vec<_>>() { if let Some(b) = self.holder(a) && !self.objs.contains_key(&b) { self.object(b, None, false, false); } }
        let v: Vec<(u64, u64)> = self.objs.iter().filter(|x| !self.beside.contains_key(x.0)).map(|(a, o)| (*a, o.acc.iter().map(|x| x.0.max(0) as u64 + x.1 as u64).max().unwrap_or(0))).collect(); let mut i = 0;
        while i < v.len() { let (b, n) = v[i]; let mut end = b + n; let mut j = i + 1; while j < v.len() && v[j].0 < end { end = end.max(v[j].0 + v[j].1); j += 1 }
            if j > i + 1 { let o = self.objs.get_mut(&b).unwrap(); if !o.indexed && !o.taken || o.size > 0 { o.size = o.size.max(end - b); } o.joined = true; o.span = o.span.max(end - b); for x in &v[i + 1..j] { self.beside.insert(x.0, (b, (x.0 - b) as i64)); } } i = j }
    }
    fn kind(&self, a: u64) -> (Option<u8>, u8) { let o = &self.objs[&a]; let ws: BTreeSet<u8> = o.acc.iter().map(|x| x.1).collect(); let w = if ws.len() == 1 { *ws.first().unwrap() } else { 1 }; if !o.indexed && !o.taken && !o.joined && ws.len() == 1 { (None, w) } else { (Some(w), w) } }
    fn fname(&mut self, a: u64) -> String { let a = if self.e.arch == crate::elf::Arch::Arm { a & !1 } else { a }; if let Some(n) = self.d.stub_name(a) { return clean(&n) } self.calls.insert(a); fname(&self.syms, a) }
    fn index(&mut self, t: &[E], n: u8, c: i64) -> Option<String> {
        let mut o = String::new();
        if c % n as i64 != 0 || t.iter().any(|x| scaled(x).1 % n as u64 != 0) { return None }
        for x in t { let (x, f) = scaled(x); let f = f / n as u64; let src = x.clone(); let x = self.ex(&x); let x = if self.z == 4 && matches!(x.2.k, Kd::Int | Kd::Bool) && x.2.w <= 4 { x } else if self.z == 4 { self.conv(x, 4, Some(false)) } else if x.2.k == Kd::Int && x.2.w < 8 && x.2.s && !x.2.sx || !matches!(x.2.k, Kd::Int | Kd::Bool) { self.conv(x, 8, Some(false)) } else if c != 0 && x.2.w < 8 && x.2.w >= 4 && !x.2.sx && x.2.k == Kd::Int && (c < 0 || self.most(&src, 0).is_none_or(|m| m + (c as u64) > 0x7fff_ffff)) { self.conv(x, 8, Some(false)) } else { x }; if !o.is_empty() { o.push_str(" + ") } o.push_str(&if f == 1 { par(&x.0, x.1, 4) } else { format!("{} * {f}", par(&x.0, x.1, 3)) }) }
        let c = c / n as i64; if c != 0 || o.is_empty() { if o.is_empty() { o = c.to_string() } else { let _ = write!(o, " {} {}", if c < 0 { '-' } else { '+' }, c.unsigned_abs()); } }
        Some(o)
    }
    /// `w` bytes at an address, as something that can be read or assigned.
    fn lv(&mut self, a: &E, w: u8, fl: bool) -> (String, u8) {
        let (mut t, mut c) = (vec![], 0); terms(a, self.z, &mut t, &mut c);
        // With the top bit set, a pointer to elements of the kind in the rest.
        let to = (w & 0x80 != 0).then(|| ename(w & 0x7f)); let w = if to.is_some() { self.z | 0x80 } else { w };
        let want = if let Some(t) = &to { format!("{t} *") } else if fl { if w == 4 { "float".to_string() } else { "double".into() } } else { format!("uint{}_t", w * 8) };
        let deref = |s: String| (format!("*({want}{}*){s}", if want.ends_with('*') { "" } else { " " }), 2);
        if self.objs.contains_key(&(c as u64)) && !(t.len() == 1 && matches!(t[0], E::R(r) if self.v.get(&r).is_some_and(|v| matches!(v.ty.k, Kd::Ptr(_))))) {
            let (k, n) = self.kind(c as u64); let o = self.objs[&(c as u64)].clone();
            if t.is_empty() && k.is_none() && n == w { return if o.float == fl { (o.name, 1) } else { deref(format!("&{}", o.name)) } }
            if let Some(n) = k && n == w && o.float == fl && let Some(i) = self.index(&t, n, 0) { return (format!("{}[{i}]", o.name), 1) }
            let base = if k.is_none() { format!("&{}", o.name) } else { o.name.clone() };
            if t.is_empty() { return deref(base) }
            let i = self.index(&t, 1, 0).unwrap(); let b = if n == 1 { o.name } else { format!("(uint8_t *){base}") };
            return deref(format!("({b} + {i})"));
        }
        if let Some(i) = t.iter().position(|x| matches!(x, E::R(r) if *r == SP0)) {
            t.remove(i);
            let b = self.buf(c);
            let (name, off) = self.spot(b, c);
            let i = self.index(&t, 1, off).unwrap();
            if w == 1 && !fl { return (format!("{name}[{i}]"), 1) }
            let i = grp(i); return deref(if i == "0" { name } else { format!("({name} + {i})") });
        }
        // The variable that holds the address, plus an offset.
        let base = t.iter().position(|x| matches!(x, E::R(r) if matches!(self.v[r].ty.k, Kd::Ptr(_))));
        if let Some(i) = base {
            let E::R(r) = t.remove(i) else { unreachable!() }; let v = self.v[&r].clone(); let Kd::Ptr(n) = v.ty.k else { unreachable!() };
            if esz(n) == w && (n > 64) == fl && let Some(i) = self.index(&t, w, c) { return if i == "0" { (format!("*{}", v.name), 2) } else { (format!("{}[{i}]", v.name), 1) } }
            if t.is_empty() && c == 0 { return deref(v.name) }
            let i = self.index(&t, 1, c).unwrap(); let b = if n == 1 { v.name } else { format!("(uint8_t *){}", v.name) };
            let s = if let Some(m) = i.strip_prefix('-') { format!("({b} - {m})") } else { format!("({b} + {})", grp(i)) };
            return deref(s);
        }
        let (s, p, _) = self.ptr(a);
        deref(par(&s, p, 2))
    }
    /// An address, and the size of what it points to if known.
    /// The address of something in another library, as C writes it.
    fn outside(&mut self, n: &str) -> String {
        if let Some((h, gnu, _)) = variable(n) { self.headers.insert(h); if gnu { self.headers.insert("!gnu"); } return format!("&{n}") }
        let c = clean(n); if self.e.outer_data(n) { self.helpers.insert(format!("!@{c}")); } else if let Some(h) = header(&c) { self.headers.insert(h); if declared(&c).is_some_and(|d| d.1) { self.headers.insert("!gnu"); } } else { self.helpers.insert(format!("!{c}")); } c
    }
    /// What such a variable holds, if it holds an address.
    fn held(&mut self, e: &E) -> Option<String> { if let E::Ld(a, w) = e && *w == self.z && let E::Name(n, _) = &**a && let Some(n) = n.strip_prefix("addr:") && variable(n).is_some_and(|v| v.2) { self.outside(n); Some(n.to_string()) } else { None } }
    fn ptr(&mut self, e: &E) -> (String, u8, Option<u8>) {
        if let E::Name(n, _) = e && let Some(n) = n.strip_prefix("addr:") { let s = self.outside(n); return if s.starts_with('&') { (s, 2, None) } else { (s, 1, None) } }
        if let Some(s) = self.held(e) { return (s, 1, None) }
        let (mut t, mut c) = (vec![], 0); terms(e, self.z, &mut t, &mut c);
        if t.is_empty() {
            let a = c as u64 & mask(self.z);
            if a == 0 { return ("NULL".into(), 1, None) }
            let fa = if self.e.arch == crate::elf::Arch::Arm { a & !1 } else { a };
            if self.e.func_at(fa).is_some_and(|f| f.start == fa) || self.d.stub_name(a).is_some() { return (self.fname(a), 1, None) }
            if self.objs.get(&a).is_none_or(|o| o.acc.is_empty() && !o.indexed) && let Some(s) = facts::Text::new(self.e).c(a) && !s.is_empty() && !self.syms.contains_key(&a) { return (quote(&s), 1, None) }
            if self.objs.contains_key(&a) { let (k, n) = self.kind(a); let o = &self.objs[&a]; return if k.is_none() { (format!("&{}", o.name), 2, Some(n)) } else { (o.name.clone(), 1, Some(n)) } }
            if !self.e.mapped(a) || !self.e.sections_hold(a) && !self.addr(a) { return (format!("(void *){}", num(a, 8, false)), 2, None) }
            self.object(a, None, false, false); return self.ptr(e);
        }
        if let Some(i) = t.iter().position(|x| matches!(x, E::R(r) if *r == SP0)) {
            t.remove(i); let b = self.buf(c);
            let (name, off) = self.spot(b, c);
            let i = self.index(&t, 1, off).unwrap(); return if i == "0" { (name, 1, Some(1)) } else { (format!("{name} + {}", grp(i)).replace("+ -", "- "), 4, Some(1)) };
        }
        if self.objs.contains_key(&(c as u64)) { let (k, n) = self.kind(c as u64); let o = self.objs[&(c as u64)].clone(); if let (Some(_), Some(i)) = (k, self.index(&t, n, 0)) { return (format!("{} + {}", o.name, grp(i)), 4, Some(n)) } let i = self.index(&t, 1, 0).unwrap(); return (format!("(uint8_t *){}{} + {}", if k.is_none() { "&" } else { "" }, o.name, grp(i)), 4, Some(1)) }
        if let Some(i) = t.iter().position(|x| matches!(x, E::R(r) if matches!(self.v[r].ty.k, Kd::Ptr(_)))) {
            let E::R(r) = t.remove(i) else { unreachable!() }; let v = self.v[&r].clone(); let Kd::Ptr(n) = v.ty.k else { unreachable!() };
            let (b, n, i) = match self.index(&t, esz(n), c) { Some(i) => (v.name, n, i), None => (format!("(uint8_t *){}", v.name), 1, self.index(&t, 1, c).unwrap()) };
            return if i == "0" { (b, 1, Some(n)) } else if let Some(m) = i.strip_prefix('-') { (format!("{b} - {m}"), 4, Some(n)) } else { (format!("{b} + {}", grp(i)), 4, Some(n)) };
        }
        if let E::Sel(..) = e { let x = self.ex(e); if let Kd::Ptr(n) = x.2.k { return (x.0, x.1, Some(n)) } let x = self.conv(x, self.z, Some(false)); return (format!("(void *){}", par(&x.0, x.1, 2)), 2, None) }
        // Not known to be a pointer: a number used as one.
        let e = if let E::Bi(B::Add, w, a, b) = e { E::Bi(B::Add, *w, a.clone(), b.clone()) } else { e.clone() };
        let x = self.ex(&e); let x = self.conv(x, self.z, Some(false));
        (format!("(void *){}", par(&x.0, x.1, 2)), 2, None)
    }
    /// The right-hand side for a variable, argument or result of type `t`.
    fn fit(&mut self, e: &E, t: Ty) -> String {
        match t.k {
            Kd::Fl => self.fx(e, t.w).0,
            Kd::Ptr(n) => { if *e == E::K(0) { return "NULL".into() } if let E::Ld(a, w) = e && *w == self.z { let s = self.lv(a, 0x80 | n, false); return s.0 } if let E::Ld(a, w) = e { let s = self.lv(a, *w, false); return format!("({} *){}", ename(n), par(&s.0, s.1, 2)) } let (s, p, m) = self.ptr(e); if m == Some(n) || m.is_none() && s.starts_with("(void *)") { s } else { format!("({} *){}", ename(n), par(&s, p, 2)) } }
            _ => { if let E::K(v) = e && !self.addr(*v) { return num(*v, t.w, t.s) } let e = if let E::Un(U::Zx, w, a) = e && *w >= t.w { &**a } else { e }; let x = self.ex(e); if x.2.k == Kd::Int && (x.2.w >= t.w || x.2.sx || !x.2.s) || x.2.k == Kd::Bool { x.0 } else { self.conv(x, t.w, None).0 } }
        }
    }
    fn call(&mut self, t: &Tgt, v: &[E]) -> (String, Option<char>) {
        let sig: Option<&'static str> = if let Tgt::Name(n) = t { dec::libc_text(n) } else { None };
        let u = int(8, false);
        match t {
            Tgt::Name(n) => {
                let kinds: Vec<char> = sig.map_or(vec![], |s| s[1..].chars().filter(|c| *c != '.').collect());
                let ints = v.len() - kinds.iter().filter(|c| matches!(c, 'd' | 'f')).count().min(v.len());
                let mut a = vec![];
                // Text in the program that the function reads as text is written as text, however short.
                let text = |g: &Self, e: &E| e.known().filter(|a| *a > 0xfff).and_then(|a| facts::Text::new(g.e).short(a).filter(|_| g.e.read_only(a))).map(quote);
                let (texts, fmt) = dec::text_args(n);
                let more: Option<Vec<char>> = fmt.and_then(|f| v.get(f)).and_then(|e| e.known()).and_then(|a| facts::Text::new(self.e).short(a)).map(|s| dec::format_kinds(s, n.contains("scanf"), self.e.format == "PE")).filter(|m| m.len() + kinds.len() == v.len());
                let ints = ints - more.as_ref().map_or_else(|| if sig.is_some_and(|s| s.contains('.')) { v.iter().rev().take_while(|e| flw(e).is_some() || matches!(e, E::R(r) if self.v.get(r).is_some_and(|x| x.ty.k == Kd::Fl))).count() } else { 0 }, |m| m.iter().filter(|c| **c == 'd').count()).min(ints);
                let (mut i, mut f) = (0, ints);
                for c in &kinds { if matches!(c, 'd' | 'f') { if f < v.len() { a.push(self.fx(&v[f], if *c == 'd' { 8 } else { 4 }).0); f += 1 } } else if i < ints { a.push(if let Some(s) = Some(&v[i]).filter(|_| texts.contains(&i)).and_then(|e| text(self, e)) { s } else if *c == 'p' { let s = self.ptr(&v[i]); if matches!(n.as_str(), "connect" | "bind" | "accept" | "accept4" | "getsockname" | "getpeername" | "sendto" | "recvfrom") { format!("(void *){}", par(&s.0, s.1, 2)) } else if header(n).is_none() || s.0.starts_with(['"', 'N']) { s.0 } else if s.2.is_some() && matches!(*n, ref n if n.starts_with("str") || n == "puts" || n == "atoi") { format!("(char *){}", par(&s.0, s.1, 2)) } else { s.0 } } else { let x = self.raw(&v[i]); match x { None => { let k = v[i].known().unwrap(); num(k, if k > u32::MAX as u64 && sx(k, 8) >= 0 { 8 } else { 4 }, true) } Some(x) if x.2.k == Kd::Ptr(1) || matches!(x.2.k, Kd::Ptr(_)) => format!("(uintptr_t){}", par(&x.0, x.1, 2)), Some(x) => if x.2.s && !x.2.sx && x.2.w < 8 || x.2.k != Kd::Int { let _ = &x; x.0 } else { x.0 } } }); i += 1 } }
                for c in more.iter().flatten() {
                    if *c == 'd' { if f < v.len() { a.push(self.fx(&v[f], 8).0); f += 1 } continue }
                    if i >= ints { break }
                    let s = if *c == 's' { text(self, &v[i]) } else { None };
                    a.push(match s { Some(s) => s, None if matches!(c, 's' | 'p') => self.ptr(&v[i]).0, None => { let x = self.ex(&v[i]); if x.2.k == Kd::Int && x.2.w < 8 && (*c == 'q' || *c == 'w' && self.z == 8) { format!("(uint64_t){}", par(&x.0, x.1, 2)) } else { x.0 } } }); i += 1
                }
                while i < ints { a.push(self.ex(&v[i]).0); i += 1 } while f < v.len() { a.push(self.fx(&v[f], 8).0); f += 1 }
                let n = clean(n); if let Some(h) = header(&n) { self.headers.insert(h); if declared(&n).is_some_and(|d| d.1) { self.headers.insert("!gnu"); } } else if sig.is_some() || !n.is_empty() { self.helpers.insert(format!("!{n}")); }
                (format!("{n}({})", a.join(", ")), sig.and_then(|s| s.chars().next()))
            }
            Tgt::At(a) => {
                let sig = self.sig(*a); let known = self.sigs.contains_key(a) || self.outer.contains_key(a) || *a == self.d.f.start; let ints = sig.ints.min(v.len()); let mut given = self.d.proto_of(*a).ints.min(v.len()); let mut o = vec![];
                // Printed along, a function that takes any number of arguments has the places it saves as ordinary ones.
                if !sig.more && self.d.proto_of(*a).vararg.is_some() { given = v.len() - v.iter().rev().take_while(|e| flw(e).is_some() || matches!(e, E::R(r) if self.v.get(r).is_some_and(|x| x.ty.k == Kd::Fl))).count(); if given < v.len() || given > sig.ints { let t = "a float or a long row of arguments handed to a function that takes any number of them".to_string(); if !self.d.lost.contains(&t) { self.d.lost.push(t) } } }
                for (i, t) in sig.args.iter().enumerate() { let e = if i < sig.ints { v[..given].get(i) } else { v.get(given + i - sig.ints) }; o.push(match e { None => "0".to_string(), Some(e) if known || t.k == Kd::Fl => self.fit(e, *t), Some(e) => self.word(e) }) }
                if sig.more { let p = self.d.proto_of(*a).ints; for e in v.iter().skip(p) { o.push(if flw(e).is_some() || matches!(e, E::R(r) if self.v.get(r).is_some_and(|x| x.ty.k == Kd::Fl)) { self.fx(e, 8).0 } else { self.word(e) }) } while o.len() > sig.ints && o.last().is_some_and(|x| x.contains("undefined")) { o.pop(); } }
                let rest = o.split_off(sig.args.len().min(o.len())); let mut o = spread(o, sig.ints, sig.mix); o.extend(rest);
                let _ = ints; let n = self.fname(*a); let r = match sig.ret.k { _ if sig.ret.w == 0 => 'v', Kd::Fl => if sig.ret.w == 4 { 'f' } else { 'd' }, Kd::Ptr(_) => 'p', Kd::Int if self.z == 8 && known && sig.ret.s && !sig.ret.sx && sig.ret.w <= 4 && self.e.arch != crate::elf::Arch::Riscv64 => 's', _ => 'i' }; (format!("{n}({})", o.join(", ")), Some(r))
            }
            Tgt::Ptr(e) => { let f = self.get(e, self.z, Some(false)); let o: Vec<String> = v.iter().map(|e| self.word(e)).collect(); let _ = u; let w = tyname(int(self.z, false)); (format!("(({w} (*)({})){})({})", if o.is_empty() { "void".into() } else { vec![w.as_str(); o.len()].join(", ") }, par(&f.0, f.1, 2), o.join(", ")), Some('i')) }
        }
    }
    /// What a function takes and gives, as far as is known without printing it.
    fn sig(&mut self, a: u64) -> Sig {
        if let Some(s) = self.sigs.get(&a).or(self.outer.get(&a)) { return s.clone() }
        if a == self.d.f.start { return self.own_sig() }
        let p = self.d.proto_of(a); let fl = |w: u8| Ty { w, s: true, sx: false, k: Kd::Fl };
        let mut args: Vec<Ty> = (0..p.ints.min(40)).map(|i| int(if p.eights >> i.min(31) & 1 != 0 { 8 } else { self.z }, false)).collect(); let ints = args.len(); args.extend((0..p.floats).map(|i| fl(if p.short >> i.min(31) & 1 != 0 { 4 } else { 8 })));
        Sig { ret: match p.ret { Ret::None => int(0, false), Ret::F4 => fl(4), Ret::F8 => fl(8), _ => int(if p.wide { 8 } else { self.z }, false) }, args, ints, more: p.vararg.is_some(), mix: if self.d.abi_row() { p.mix } else { 0 } }
    }
    fn own_sig(&self) -> Sig { let args: Vec<Ty> = self.d.params.iter().map(|p| self.v[&p.0].ty).collect(); Sig { ret: self.retty, ints: self.d.proto.ints.min(args.len()), args, more: false, mix: self.d.proto.mix } }
    /// An argument passed as a plain 64-bit number.
    fn word(&mut self, e: &E) -> String { let x = self.raw(e); match x { None => num(e.known().unwrap(), 8, sx(e.known().unwrap(), 8) < 0 && sx(e.known().unwrap(), 8) > -4096), Some(x) => match x.2.k { Kd::Ptr(_) => format!("(uint{}_t){}", self.z * 8, par(&x.0, x.1, 2)), Kd::Fl => self.conv(x, 8, None).0, _ => if x.2.s && !x.2.sx && x.2.w < self.z && x.2.k == Kd::Int { self.conv(x, 8, Some(false)).0 } else { x.0 } } } }
    fn stmt(&mut self, d: &D, decl: Option<Ty>) -> String {
        match d {
            D::Let(v, e) => {
                let x = self.v[v].clone(); let t = x.ty;
                let head = decl.map_or(String::new(), |t| { let n = tyname(t); if n.ends_with('*') { n } else { n + " " } });
                if decl.is_none() && let E::Bi(o, w, a, b) = e && **a == E::R(*v) && (*w == t.w || t.w <= *w && !matches!(o, B::Shr | B::Sar | B::DivU | B::DivS | B::RemU | B::RemS)) && t.k != Kd::Fl {
                    if let Kd::Ptr(n) = t.k { if *o == B::Add { let (mut q, mut c) = (vec![], 0); terms(b, self.z, &mut q, &mut c); if let Some(i) = self.index(&q, esz(n), c) { return match i.as_str() { "1" => format!("{}++;", x.name), "-1" => format!("{}--;", x.name), i if i.starts_with('-') && q.is_empty() => format!("{} -= {};", x.name, &i[1..]), i => format!("{} += {i};", x.name) } } } }
                    else {
                        let op = match o { B::Add => Some("+"), B::Sub => Some("-"), B::Mul => Some("*"), B::And => Some("&"), B::Or => Some("|"), B::Xor => Some("^"), B::Shl | B::Shr | B::Sar if self.over(b, *w) => None, B::Shl if t.w == *w => Some("<<"), B::Shr if !t.s => Some(">>"), B::Sar if t.s => Some(">>"), B::DivU | B::RemU if !t.s => Some(if *o == B::DivU { "/" } else { "%" }), B::DivS | B::RemS if t.s => Some(if *o == B::DivS { "/" } else { "%" }), _ => None };
                        if let Some(op) = op {
                            if *o == B::Add && let E::K(k) = **b && !self.addr(k) { let k = sx(k, *w); return match k { 1 => format!("{}++;", x.name), -1 => format!("{}--;", x.name), k if k < 0 && k > -0x1000_0000 => format!("{} -= {};", x.name, num(k.unsigned_abs(), 8, true)), k => format!("{} += {};", x.name, num(k as u64, *w, t.s)) } }
                            let sg = if matches!(o, B::DivU | B::RemU) { Some(false) } else if matches!(o, B::DivS | B::RemS) { Some(true) } else { None };
                            let y = if matches!(o, B::Shl | B::Shr | B::Sar) { self.get(b, 4, None) } else { self.get(b, t.w, sg) }; return format!("{} {op}= {};", x.name, y.0);
                        }
                    }
                }
                format!("{head}{} = {};", x.name, self.fit(e, t))
            }
            D::St(a, v, w) => {
                let fl = flw(v) == Some(*w) || matches!(v, E::R(r) if *r != SP0 && self.v[r].ty.k == Kd::Fl && self.v[r].ty.w == *w);
                let pv = if *w == self.z && !fl { self.pt(v) } else { None };
                if let Some(x) = pv { let l = self.lv(a, 0x80 | x.2, false).0; return format!("{l} = {};", x.0) }
                let l = self.lv(a, *w, fl).0;
                // x = x + y at one place in memory.
                if let E::Bi(o @ (B::Add | B::Sub | B::And | B::Or | B::Xor), n, p, q) = v && n == w && **p == ld(a.clone(), *w) { if *o == B::Add && let E::K(k) = **q && !self.addr(k) { let k = sx(k, *w); let l2 = if l.starts_with('*') { format!("({l})") } else { l.clone() }; return match k { 1 => format!("{l2}++;"), -1 => format!("{l2}--;"), k if k < 0 => format!("{l} -= {};", num(k.unsigned_abs(), 8, true)), k => format!("{l} += {};", num(k as u64, *w, false)) } } let y = self.get(q, *w, None); return format!("{l} {}= {};", match o { B::Add => "+", B::Sub => "-", B::And => "&", B::Or => "|", _ => "^" }, y.0) }
                let r = if fl { self.fx(v, *w).0 } else { self.fit(v, int(*w, false)) };
                let r = if !fl && *w == self.z && self.raw(v).is_some_and(|x| matches!(x.2.k, Kd::Ptr(_))) { format!("(uint{}_t){}", w * 8, { let x = self.ex(v); par(&x.0, x.1, 2) }) } else { r };
                format!("{l} = {r};")
            }
            D::Call(r, t, a) => {
                let (s, k) = self.call(t, a);
                // A 32-bit result leaves the rest of the register empty, not filled with its sign.
                let s = if let (Tgt::At(f), Some(v)) = (t, r) && self.z == 8 && self.v[v].ty.k == Kd::Int && self.v[v].ty.w == 8 && !self.v[v].ty.s { let g = self.sig(*f).ret; if g.k == Kd::Int && g.w == 4 && g.s && !g.sx && self.e.arch != crate::elf::Arch::Riscv64 { format!("(uint32_t){s}") } else { s } } else { s };
                match r { None => format!("{s};"), Some(r) => { let x = self.v[r].clone(); let head = decl.map_or(String::new(), |t| { let n = tyname(t); if n.ends_with('*') { n } else { n + " " } }); let s = match (x.ty.k, k) { (Kd::Ptr(n), Some('p')) => { let _ = n; s } (Kd::Ptr(n), Some('s')) => format!("({} *)(uintptr_t)(uint32_t){s}", ename(n)), (Kd::Int, Some('s')) if x.ty.w == 8 => format!("(uint32_t){s}"), (Kd::Ptr(n), _) => format!("({} *){s}", ename(n)), (Kd::Int, Some('p')) => format!("(uintptr_t){s}"), (Kd::Int, Some('d' | 'f')) => { let h = if k == Some('d') { "double_bits" } else { "float_bits" }; self.helpers.insert(h.into()); format!("{h}({s})") } (Kd::Fl, Some('d' | 'f')) => s, (Kd::Fl, _) => { let h = if x.ty.w == 4 { "bits_float" } else { "bits_double" }; self.helpers.insert(h.into()); format!("{h}({s})") } _ => s }; format!("{head}{} = {s};", x.name) } }
            }
            D::Raw(t) => format!("/* not translated: {t} */"),
        }
    }
}
trait Pipe: Sized { fn pipe<T>(self, f: impl FnOnce(Self) -> T) -> T { f(self) } }
impl Pipe for X {}
fn bufname(at: i64) -> String { if at < 0 { format!("buf_{:x}", -at) } else { format!("stack_{at:x}") } }
pub fn fname(syms: &HashMap<u64, (String, u64)>, a: u64) -> String { syms.get(&a).map_or_else(|| format!("sub_{a:x}"), |s| clean(&s.0)) }

fn lanes(o: &Vo, up: bool) -> (String, Vec<usize>) {
    use Vf::*;
    let h = up as usize; let n = format!("{:?}", o.op).to_lowercase().replace("(true)", "_s").replace("(false)", "_u").replace(['(', ')'], "");
    let bits = o.w as u32 * 8;
    let imm = if matches!(o.op, ShrI(_) | SraI(_) | RShrI(_) | RSraI(_) | Sri | ShlI | Sli) { format!("_by{}", o.imm & 255) } else { String::new() };
    match o.op {
        Neg | Abs | Not | Cnt | Clz | Cls | Rbit | Gt0 | Ge0 | Eq0 | Le0 | Lt0 | FNeg | FAbs | FSqrt | FGt0 | FGe0 | FEq0 | FLe0 | FLt0 | CvtSF | CvtUF | CvtFS | CvtFU | ShrI(_) | RShrI(_) | ShlI | Rev(_) => (format!("v_{n}{bits}{imm}"), vec![h]),
        SraI(_) | RSraI(_) | Sri | Sli => (format!("v_{n}{bits}{imm}"), vec![h, h, h + 4]),
        Mla | Mls | FMla | FMls | Aba(_) | Bsl | Bit | Bif => (format!("v_{n}{bits}"), vec![h, h + 2, h + 4]),
        And | Bic | Or | Orn | Eor | Add | Sub | Mul | HAdd(_) | RHAdd(_) | QAdd(_) | QSub(_) | Gt(_) | Ge(_) | Tst | Eq | Shl(_) | Max(_) | Min(_) | Abd(_) | Pmul | FAdd | FSub | FMul | FDiv | FMax | FMin | FMaxN | FMinN | FAbd | FEq | FGe | FGt => (format!("v_{n}{bits}"), vec![h, h + 2]),
        _ => (format!("v_{n}{bits}_{}{}", if up { "high" } else { "low" }, if o.imm != 0 || o.n != 16 { format!("_{:x}_{}", o.imm & 255 | (o.imm >> 63) << 8, o.n) } else { String::new() }), vec![0, 1, 2, 3, 4, 5]),
    }
}
/// The C body of a vector helper that works on one 64-bit half.
fn vec_c(o: &Vo, up: bool, name: &str) -> Option<String> {
    use Vf::*;
    let bits = o.w as u32 * 8; let (u, i) = (format!("uint{bits}_t"), format!("int{bits}_t")); let sh = o.imm & 255;
    let t = |s: bool| if s { i.clone() } else { u.clone() };
    let f = if o.w == 4 { ("bits_float", "float_bits") } else { ("bits_double", "double_bits") };
    let wide = if o.w == 8 { "__int128" } else { "int64_t" };
    let fl = |op: &str| format!("{}({}(x) {op} {}(y))", f.1, f.0, f.0); let fc = |op: &str, y: &str| format!("{}(x) {op} {y} ? -1 : 0", f.0);
    let lane = |e: String| Some(e);
    let one = match o.op {
        And => lane("x & y".into()), Bic => lane("x & ~y".into()), Or => lane("x | y".into()), Orn => lane("x | ~y".into()), Eor => lane("x ^ y".into()), Not => lane("~x".into()), Bsl => lane("(z & x) | (~z & y)".into()), Bit => lane("(y & x) | (~y & z)".into()), Bif => lane("(y & z) | (~y & x)".into()),
        Add => lane("x + y".into()), Sub => lane("x - y".into()), Mul => lane("(uint64_t)x * y".into()), Mla => lane("z + (uint64_t)x * y".into()), Mls => lane("z - (uint64_t)x * y".into()), Neg => lane("-(uint64_t)x".into()), Abs => lane(format!("({i})x < 0 ? -(uint64_t)x : x")),
        Cnt => lane("__builtin_popcountll(x)".into()), Clz => lane(format!("x ? __builtin_clzll(x) - {} : {bits}", 64 - bits)), HAdd(s) => lane(format!("(({wide})({})x + ({})y) >> 1", t(s), t(s))), RHAdd(s) => lane(format!("(({wide})({})x + ({})y + 1) >> 1", t(s), t(s))),
        QAdd(s) | QSub(s) if o.w < 8 => { let op = if matches!(o.op, QAdd(_)) { '+' } else { '-' }; let (lo, hi) = if s { (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1) } else { (0, (1i64 << bits) - 1) }; lane(format!("(int64_t)({t})x {op} ({t})y < {lo}LL ? {lo}LL : (int64_t)({t})x {op} ({t})y > {hi}LL ? {hi}LL : (int64_t)({t})x {op} ({t})y", t = t(s))) }
        Gt(s) => lane(format!("({t})x > ({t})y ? -1 : 0", t = t(s))), Ge(s) => lane(format!("({t})x >= ({t})y ? -1 : 0", t = t(s))), Tst => lane("x & y ? -1 : 0".into()), Eq => lane("x == y ? -1 : 0".into()), Max(s) => lane(format!("({t})x > ({t})y ? x : y", t = t(s))), Min(s) => lane(format!("({t})x < ({t})y ? x : y", t = t(s))),
        Abd(s) => lane(format!("({t})x > ({t})y ? x - y : y - x", t = t(s))), Aba(s) => lane(format!("z + (({t})x > ({t})y ? x - y : y - x)", t = t(s))), Shl(s) => lane(format!("(int8_t)y >= {bits} ? 0 : (int8_t)y >= 0 ? (uint64_t)x << (int8_t)y : (int8_t)y > -{bits} ? ({t})x >> -(int8_t)y : ({t})x >> {} >> 1", bits - 1, t = t(s))),
        Gt0 => lane(format!("({i})x > 0 ? -1 : 0")), Ge0 => lane(format!("({i})x >= 0 ? -1 : 0")), Eq0 => lane("x == 0 ? -1 : 0".into()), Le0 => lane(format!("({i})x <= 0 ? -1 : 0")), Lt0 => lane(format!("({i})x < 0 ? -1 : 0")),
        ShrI(s) => lane(if sh as u32 >= bits { if s { format!("({i})x >> {}", bits - 1) } else { "0".into() } } else { format!("({})x >> {sh}", t(s)) }), SraI(s) => lane(if sh as u32 >= bits { if s { format!("z + (({i})x >> {})", bits - 1) } else { "z".into() } } else { format!("z + (({})x >> {sh})", t(s)) }), ShlI => lane(format!("(uint64_t)x << {sh}")), Sli => lane(format!("(uint64_t)x << {sh} | (z & ((1ULL << {sh}) - 1))")), RShrI(s) => lane(format!("(({wide})({})x + (({wide})1 << {})) >> {sh}", t(s), sh.saturating_sub(1))),
        FAdd => lane(fl("+")), FSub => lane(fl("-")), FMul => lane(fl("*")), FDiv => lane(fl("/")), FMla | FMls => lane(format!("{}(fma{}({}{}(x), {}(y), {}(z)))", f.1, if o.w == 4 { "f" } else { "" }, if o.op == FMls { "-" } else { "" }, f.0, f.0, f.0)), FEq => lane(fc("==", &format!("{}(y)", f.0))), FGe => lane(fc(">=", &format!("{}(y)", f.0))), FGt => lane(fc(">", &format!("{}(y)", f.0))), FGt0 => lane(fc(">", "0")), FGe0 => lane(fc(">=", "0")), FEq0 => lane(fc("==", "0")), FLe0 => lane(fc("<=", "0")), FLt0 => lane(fc("<", "0")),
        FNeg => lane(format!("x ^ ({u})1 << {}", bits - 1)), FAbs => lane(format!("x & ~(({u})1 << {})", bits - 1)), FSqrt => lane(format!("{}(sqrt{}({}(x)))", f.1, if o.w == 4 { "f" } else { "" }, f.0)), CvtSF => lane(format!("{}(({i})x)", f.1)), CvtUF => lane(format!("{}(x)", f.1)), CvtFS => lane(format!("({i}){}(x)", f.0)), CvtFU => lane(format!("({u}){}(x)", f.0)),
        FMaxN | FMax => lane(format!("{}(fmax{}({}(x), {}(y)))", f.1, if o.w == 4 { "f" } else { "" }, f.0, f.0)), FMinN | FMin => lane(format!("{}(fmin{}({}(x), {}(y)))", f.1, if o.w == 4 { "f" } else { "" }, f.0, f.0)),
        Pmul => return Some(format!("static inline uint64_t {name}(uint64_t a, uint64_t b) {{\n    uint64_t r = 0;\n    for (int i = 0; i < 64; i += {bits}) {{ uint64_t x = a >> i & {m:#x}, y = b >> i & {m:#x}, t = 0; for (int k = 0; k < {bits}; k++) if (y >> k & 1) t ^= x << k; r |= (t & {m:#x}ULL) << i; }}\n    return r;\n}}\n", m = mask(o.w))),
        Rbit => return Some(format!("static inline uint64_t {name}(uint64_t a) {{\n    uint64_t r = 0;\n    for (int i = 0; i < 64; i++) r |= (a >> i & 1) << ((i | {m}) - (i & {m}));\n    return r;\n}}\n", m = bits - 1)),
        Rev(g) => { let per = g as u32 / o.w as u32; return Some(format!("static inline uint64_t {name}(uint64_t a) {{\n    uint64_t r = 0;\n    for (int i = 0; i < {}; i++) r |= (a >> ((i / {per} * {per} + {} - i % {per}) * {bits}) & {:#x}ULL) << (i * {bits});\n    return r;\n}}\n", 64 / bits, per - 1, mask(o.w))) }
        Sri => lane(if sh as u32 >= bits { "z".into() } else { format!("x >> {sh} | (z & ~({:#x}ULL >> {sh}))", mask(o.w)) }),
        RSraI(s) if sh > 0 => { let r = format!("(sh > 1 || {bits} < 64 ? (({t})x >> {}) + (({t})x >> {} & 1) : (({t})x >> 1) + (x & 1))", sh.min(bits as u64 - 1).max(if sh == bits as u64 { 0 } else { sh }), sh - 1, t = t(s)).replace("sh > 1", if sh > 1 { "1" } else { "0" }); let r = if sh == bits as u64 { format!("({}x >> {} & 1)", if s { format!("(({i})x >> {}) + ", bits - 1) } else { String::new() }, sh - 1) } else { r }; lane(if matches!(o.op, RSraI(_)) { format!("z + {r}") } else { r }) }
        Cls => lane(format!("(x ^ (({i})x >> {k})) == 0 ? {k} : __builtin_clzll((uint64_t)({u})(x ^ (({i})x >> {k}))) - {}", 64 - bits + 1, k = bits - 1)),
        FAbd => lane(format!("{}(fabs{}({}(x) - {}(y)))", f.1, if o.w == 4 { "f" } else { "" }, f.0, f.0)),
        _ => None,
    };
    if let Some(e) = one {
        let (_, args) = lanes(o, up); let names = ["a", "b", "c"]; let k = args.len();
        let ps: Vec<String> = names[..k].iter().map(|n| format!("uint64_t {n}")).collect(); let vs: Vec<String> = names[..k].iter().zip(["x", "y", "z"]).map(|(a, x)| format!("{x} = {a} >> i")).collect();
        return Some(format!("static inline uint64_t {name}({}) {{\n    uint64_t r = 0;\n    for (int i = 0; i < 64; i += {bits}) {{\n        {u} {};{}\n        r |= (uint64_t)({u})({e}) << i;\n    }}\n    return r;\n}}\n", ps.join(", "), vs.join(", "), if k == 3 { " (void)y;" } else { "" }));
    }
    // Operations that move or combine elements; `j` counts elements of the result.
    let w = o.w as u32; let n = o.n as u32; let q = if o.imm & 1 != 0 { 8 / w } else { 0 }; let top = o.imm >> 63 != 0;
    let (ow, e) = match o.op {
        Zip1 | Zip2 => (w, format!("lane(j % 2 ? b : a, {w}, j / 2 + {})", if o.op == Zip2 { n / w / 2 } else { 0 })), Uzp1 | Uzp2 => { let h = n / w / 2; let k = (o.op == Uzp2) as u32; (w, format!("j < {h} ? lane(a, {w}, j * 2 + {k}) : lane(b, {w}, (j - {h}) * 2 + {k})")) } Trn1 | Trn2 => { let k = (o.op == Trn2) as u32; (w, format!("j % 2 ? lane(b, {w}, j - 1 + {k}) : lane(a, {w}, j + {k})")) }
        Dup => (w, format!("lane(a, {w}, {})", o.imm)), Ins(d) => (w, format!("j == {d} ? lane(a, {w}, {}) : lane(c, {w}, j)", o.imm)), Ext => (1, format!("j + {} < {n} ? lane(a, 1, j + {}) : lane(b, 1, j + {} - {n})", o.imm, o.imm, o.imm)),
        Xtn | Shrn => { let s = if o.op == Shrn { sh } else { 0 }; (w, if top { format!("j < {k} ? lane(c, {w}, j) : lane(a, {}, j - {k}) >> {s}", w * 2, k = 8 / w) } else { format!("j < {} ? lane(a, {}, j) >> {s} : 0", 8 / w, w * 2) }) }
        ShllI(s) => { let q = if top { 8 / w } else { 0 }; (w * 2, format!("{}(a, {w}, j + {q}) << {sh}", if s { "(uint64_t)slane" } else { "lane" })) } Shll => (w * 2, format!("lane(a, {w}, j + {q}) << {bits}")),
        AddL(s) | SubL(s) | MulL(s) | MlaL(s) | MlsL(s) | AbdL(s) | AbaL(s) => { let g = if s { "slane" } else { "(int64_t)lane" }; let (x, y) = (format!("{g}(a, {w}, j + {q})"), format!("{g}(b, {w}, j + {q})")); let z = format!("lane(c, {}, j)", w * 2); let abs = format!("({x} > {y} ? {x} - {y} : {y} - {x})"); (w * 2, match o.op { AddL(_) => format!("{x} + {y}"), SubL(_) => format!("{x} - {y}"), MulL(_) => format!("(uint64_t){x} * (uint64_t){y}"), MlaL(_) => format!("{z} + (uint64_t){x} * (uint64_t){y}"), MlsL(_) => format!("{z} - (uint64_t){x} * (uint64_t){y}"), AbdL(_) => abs, _ => format!("{z} + {abs}") }) }
        AddW(s) | SubW(s) => (w * 2, format!("lane(a, {}, j) {} {}(b, {w}, j + {q})", w * 2, if matches!(o.op, AddW(_)) { '+' } else { '-' }, if s { "slane" } else { "lane" })),
        AddP => { let h = n / w / 2; (w, if n == 8 && w == 8 { "j == 0 ? a[0] + a[1] : 0".into() } else { format!("j < {h} ? lane(a, {w}, j * 2) + lane(a, {w}, j * 2 + 1) : lane(b, {w}, (j - {h}) * 2) + lane(b, {w}, (j - {h}) * 2 + 1)") }) }
        AddLP(s) | AdaLP(s) => { let g = if s { "slane" } else { "lane" }; (w * 2, format!("{g}(a, {w}, j * 2) + {g}(a, {w}, j * 2 + 1){}", if matches!(o.op, AdaLP(_)) { format!(" + lane(c, {}, j)", w * 2) } else { String::new() })) }
        AddV | AddLV(_) | MaxV(_) | MinV(_) => { let s = matches!(o.op, AddLV(true) | MaxV(true) | MinV(true)); let g = if s { "slane" } else { "(int64_t)lane" }; let ow = if matches!(o.op, AddLV(_)) { w * 2 } else { w }; let step = match o.op { MaxV(_) => format!("if ({g}(a, {w}, k) > t) t = {g}(a, {w}, k);"), MinV(_) => format!("if ({g}(a, {w}, k) < t) t = {g}(a, {w}, k);"), _ => format!("t += {g}(a, {w}, k);") }; let first = if matches!(o.op, MaxV(_) | MinV(_)) { format!("{g}(a, {w}, 0)") } else { "0".into() };
            return Some(format!("static inline uint64_t {name}(uint64_t al, uint64_t ah, uint64_t bl, uint64_t bh, uint64_t cl, uint64_t ch) {{\n    const uint64_t a[2] = {{al, ah}};\n    int64_t t = {first};\n    (void)bl; (void)bh; (void)cl; (void)ch;\n    for (int k = 0; k < {}; k++) {step}\n    return {};\n}}\n", n / w, if up { "0".into() } else { format!("(uint{}_t)t", ow * 8) })) }
        Tbl(k) | Tbx(k) => (1, { let miss = if matches!(o.op, Tbx(_)) { "lane(c, 1, j)" } else { "0" }; if k == 1 { format!("lane(b, 1, j) < 16 ? lane(a, 1, lane(b, 1, j)) : {miss}") } else { return None } }),
        MaxP(s) | MinP(s) => { let h = n / w / 2; let g = if s { "slane" } else { "lane" }; let c = if matches!(o.op, MaxP(_)) { '>' } else { '<' }; let p = |v: &str, j: &str| { let (x, y) = (format!("{g}({v}, {w}, {j} * 2)"), format!("{g}({v}, {w}, {j} * 2 + 1)")); format!("({x} {c} {y} ? {x} : {y})") }; (w, format!("j < {h} ? {} : j < {} ? {} : 0", p("a", "j"), h * 2, p("b", &format!("(j - {h})")))) }
        AddHn | SubHn => { let e = |j: &str| format!("(lane(a, {ww}, {j}) {} lane(b, {ww}, {j})) >> {bits}", if o.op == AddHn { '+' } else { '-' }, ww = w * 2); (w, if top { format!("j < {k} ? lane(c, {w}, j) : {}", e(&format!("j - {}", 8 / w)), k = 8 / w) } else { format!("j < {} ? {} : 0", 8 / w, e("j")) }) }
        RShrn => { let e = |j: &str| format!("(lane(a, {ww}, {j}) + (1ULL << {})) >> {sh}", sh.max(1) - 1, ww = w * 2); (w, if top { format!("j < {k} ? lane(c, {w}, j) : {}", e(&format!("j - {}", 8 / w)), k = 8 / w) } else { format!("j < {} ? {} : 0", 8 / w, e("j")) }) }
        QXtn(s) | QShrn(s) => { let sh = if matches!(o.op, QShrn(_)) { sh } else { 0 }; let g = if s { "slane" } else { "lane" }; let (lo, hi) = if s { (format!("-{}LL", 1u64 << (bits - 1)), format!("{}LL", (1u64 << (bits - 1)) - 1)) } else { ("0".into(), format!("{}ULL", (1u64 << bits) - 1)) }; let e = |j: &str| { let x = format!("({g}(a, {}, {j}) >> {sh})", w * 2); if s { format!("({x} < {lo} ? {lo} : {x} > {hi} ? {hi} : {x})") } else { format!("({x} > {hi} ? {hi} : {x})") } }; (w, if top { format!("j < {k} ? lane(c, {w}, j) : {}", e(&format!("j - {}", 8 / w)), k = 8 / w) } else { format!("j < {} ? {} : 0", 8 / w, e("j")) }) }
        QXtun | QShrun => { let sh = if o.op == QShrun { sh } else { 0 }; let hi = (1u64 << bits) - 1; let e = |j: &str| { let x = format!("(slane(a, {}, {j}) >> {sh})", w * 2); format!("({x} < 0 ? 0 : {x} > {hi}LL ? {hi}LL : {x})") }; (w, if top { format!("j < {k} ? lane(c, {w}, j) : {}", e(&format!("j - {}", 8 / w)), k = 8 / w) } else { format!("j < {} ? {} : 0", 8 / w, e("j")) }) }
        FAddP => { let h = n / w / 2; let (t, g) = if w == 4 { ("float_bits", "bits_float") } else { ("double_bits", "bits_double") }; let p = |v: &str, j: &str| format!("{t}({g}(lane({v}, {w}, {j} * 2)) + {g}(lane({v}, {w}, {j} * 2 + 1)))"); if n == 8 && w == 8 { (w, format!("j == 0 ? {} : 0", p("a", "0"))) } else { (w, format!("j < {h} ? {} : j < {} ? {} : 0", p("a", "j"), h * 2, p("b", &format!("(j - {h})")))) } }
        Pmul => return None,
        _ => return None,
    };
    let per = 8 / ow; let start = if up { per } else { 0 };
    Some(format!("static inline uint64_t {name}(uint64_t al, uint64_t ah, uint64_t bl, uint64_t bh, uint64_t cl, uint64_t ch) {{\n    const uint64_t a[2] = {{al, ah}}, b[2] = {{bl, bh}}, c[2] = {{cl, ch}};\n    uint64_t r = 0;\n    (void)a; (void)b; (void)c;\n    for (int i = 0; i < {per}; i++) {{\n        int j = i + {start};\n        r |= (uint64_t)(uint{}_t)({e}) << (i * {});\n    }}\n    return r;\n}}\n", ow * 8, ow * 8))
}
/// A condition code worked out the long way.
fn flag_c(n: &str, c: C, op: Fo, w: u8) -> String {
    let b = w as u32 * 8; let m = mask(w);
    let (r, bo, v) = match op { Fo::Sub => ("a - b", "a < b", "(a ^ b) & (a ^ r)"), Fo::Sbb => ("a - b - c", "a < b || (c && a == b)", "(a ^ b) & (a ^ r)"), Fo::Add => ("a + b", "r < a", "(a ^ r) & (b ^ r)"), Fo::AddA => ("a + b", "!(r < a)", "(a ^ r) & (b ^ r)"), Fo::Adc => ("a + b + c", "r < a || (c && r == a)", "(a ^ r) & (b ^ r)"), Fo::AdcA => ("a + b + c", "!(r < a || (c && r == a))", "(a ^ r) & (b ^ r)"), Fo::LogicC => ("a", "c != 0", ""), Fo::LogicA => ("a", "1", ""), _ => ("a", "0", "") };
    let v = if v.is_empty() { if op == Fo::LogicC { "b & 1".into() } else { "0".into() } } else { format!("({v}) >> {} & 1", b - 1) };
    let t = match c { C::Z => "z", C::Nz => "!z", C::S => "s", C::Ns => "!s", C::O => "v", C::No => "!v", C::P => "p", C::Np => "!p", C::B => "lt", C::Ae => "!lt", C::Be => "lt || z", C::A => "!lt && !z", C::L => "s != v", C::Ge => "s == v", C::Le => "z || s != v", C::G => "!z && s == v", _ => "0" };
    format!("static inline int {n}(uint64_t a, uint64_t b, uint64_t c) {{\n    uint64_t r = ({r}) & {m:#x}ULL;\n    int z = r == 0, s = r >> {} & 1, lt = {bo}, v = {v}, p = !(__builtin_popcount(r & 255) & 1);\n    (void)b; (void)c; (void)z; (void)s; (void)lt; (void)v; (void)p;\n    return {t};\n}}\n", b - 1)
}
fn helper_c(n: &str) -> Option<String> {
    let num = |p: &str| n.strip_prefix(p).and_then(|x| x.parse::<u32>().ok());
    Some(match n {
        "float_bits" => "static inline uint32_t float_bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }\n".into(), "bits_float" => "static inline float bits_float(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }\n".into(), "double_bits" => "static inline uint64_t double_bits(double f) { uint64_t u; memcpy(&u, &f, 8); return u; }\n".into(), "bits_double" => "static inline double bits_double(uint64_t u) { double f; memcpy(&f, &u, 8); return f; }\n".into(),
        "mulhi_u64" => "static inline uint64_t mulhi_u64(uint64_t a, uint64_t b) { return (unsigned __int128)a * b >> 64; }\n".into(), "mulhi_s64" => "static inline uint64_t mulhi_s64(int64_t a, int64_t b) { return (__int128)a * b >> 64; }\n".into(), "mulhi_su64" => "static inline uint64_t mulhi_su64(int64_t a, uint64_t b) { return (__int128)a * b >> 64; }\n".into(),
        "thread_pointer" => "static inline uint64_t thread_pointer(void) { return (uint64_t)__builtin_thread_pointer(); }\n".into(),
        "sign_bits" => "static inline uint64_t sign_bits(uint64_t lo, uint64_t hi) { uint64_t r = 0; for (int i = 0; i < 8; i++) r |= (lo >> (i * 8 + 7) & 1) << i | (hi >> (i * 8 + 7) & 1) << (i + 8); return r; }\n".into(),
        "sum_abs_diff8" => "static inline uint64_t sum_abs_diff8(uint64_t a, uint64_t b) { uint64_t r = 0; for (int i = 0; i < 64; i += 8) { int x = a >> i & 255, y = b >> i & 255; r += x > y ? x - y : y - x; } return r; }\n".into(),
        "pick8" => "static inline uint64_t pick8(uint64_t lo, uint64_t hi, uint64_t which) { uint64_t t[2] = {lo, hi}, r = 0; for (int i = 0; i < 64; i += 8) { int k = which >> i & 255; if (k < 128) r |= (t[k >> 3 & 1] >> ((k & 7) * 8) & 255) << i; } return r; }\n".into(),
        "fill" => "static inline void fill(void *p, uint64_t v, uint64_t n, uint64_t w) { for (uint64_t i = 0; i < n; i++) ((uint8_t *)p)[i] = v >> (i % w * 8); }\n".into(),
        _ if n.starts_with("pack_") => { let w: u32 = if n.ends_with("16") { 16 } else { 8 }; let u = n.contains("su"); let (lo, hi) = if u { (0i64, (1 << w) - 1) } else { (-(1i64 << (w - 1)), (1i64 << (w - 1)) - 1) }; let k = 32 / w; format!("static inline uint64_t {n}(uint64_t a, uint64_t b) {{ uint64_t v[2] = {{a, b}}, r = 0; for (int i = 0; i < {}; i++) {{ int64_t x = (int{}_t)(v[i / {k}] >> (i % {k} * {})); r |= (uint64_t)(uint{w}_t)(x < {lo} ? {lo} : x > {hi} ? {hi} : x) << (i * {w}); }} return r; }}\n", 64 / w, w * 2, w * 2) }
        _ if n.starts_with("crc32") => { let (poly, k) = match &n[5..] { "b" => (0xedb8_8320u32, 1), "h" => (0xedb8_8320, 2), "w" => (0xedb8_8320, 4), "x" => (0xedb8_8320, 8), "cb" => (0x82f6_3b78, 1), "ch" => (0x82f6_3b78, 2), "cw" => (0x82f6_3b78, 4), _ => (0x82f6_3b78, 8) }; format!("static inline uint32_t {n}(uint32_t c, uint64_t v) {{ for (int i = 0; i < {k}; i++) {{ c ^= v >> (i * 8) & 255; for (int b = 0; b < 8; b++) c = c >> 1 ^ (c & 1 ? {poly:#x}u : 0); }} return c; }}\n") }
        _ => {
            if let Some(b) = num("rotl") { return Some(format!("static inline uint{b}_t rotl{b}(uint{b}_t x, unsigned n) {{ n &= {}; return n ? x << n | x >> ({b} - n) : x; }}\n", b - 1)) } if let Some(b) = num("rotr") { return Some(format!("static inline uint{b}_t rotr{b}(uint{b}_t x, unsigned n) {{ n &= {}; return n ? x >> n | x << ({b} - n) : x; }}\n", b - 1)) }
            if let Some(b) = num("leading_zeros") { return Some(format!("static inline int leading_zeros{b}(uint{b}_t x) {{ return x ? __builtin_clzll(x) - {} : {b}; }}\n", 64 - b)) } if let Some(b) = num("leading_ones") { return Some(format!("static inline int leading_ones{b}(uint{b}_t x) {{ x = ~x; return x ? __builtin_clzll(x) - {} : {b}; }}\n", 64 - b)) }
            if let Some(b) = num("trailing_zeros") { return Some(format!("static inline int trailing_zeros{b}(uint{b}_t x) {{ return x ? __builtin_ctzll(x) : {b}; }}\n")) } if let Some(b) = num("count_ones") { return Some(format!("static inline int count_ones{b}(uint{b}_t x) {{ return __builtin_popcountll(x); }}\n")) } if let Some(b) = num("swap_bytes") { return Some(format!("static inline uint{b}_t swap_bytes{b}(uint{b}_t x) {{ return __builtin_bswap{b}(x); }}\n")) }
            if let Some(b) = num("reverse_bits") { return Some(format!("static inline uint{b}_t reverse_bits{b}(uint{b}_t x) {{ uint{b}_t r = 0; for (int i = 0; i < {b}; i++) r = r << 1 | (x >> i & 1); return r; }}\n")) }
            for (p, op) in [("div_wide", '/'), ("rem_wide", '%')] { if let Some(k) = n.strip_prefix(p) { let s = k.starts_with("_s"); let b: u32 = k[2..].parse().ok()?; let (big, small) = if b == 64 { (if s { "__int128".to_string() } else { "unsigned __int128".into() }, "unsigned __int128") } else { (format!("{}int{}_t", if s { "" } else { "u" }, b * 2), "uint64_t") }; return Some(format!("static inline uint{b}_t {n}(uint{b}_t hi, uint{b}_t lo, uint{b}_t d) {{ return ({big})(({small})hi << {b} | lo) {op} ({}int{b}_t)d; }}\n", if s { "" } else { "u" })) } }
            return None;
        }
    })
}
fn occurs(n: &N, r: Reg) -> bool { match n { N::S(d) | N::Dl(d) => matches!(d, D::Let(q, _) | D::Call(Some(q), ..) if *q == r) || d_reads(d, r), N::If(c, a, b) => reads(c, r) || a.iter().chain(b).any(|n| occurs(n, r)), N::Loop(c, b) => c.as_ref().is_some_and(|c| reads(c, r)) || b.iter().any(|n| occurs(n, r)), N::Do(b, c) => reads(c, r) || b.iter().any(|n| occurs(n, r)), N::For(i, c, s, b) => i.iter().chain([s]).any(|d| matches!(&**d, D::Let(q, _) if *q == r) || d_reads(d, r)) || reads(c, r) || b.iter().any(|n| occurs(n, r)), N::Switch(c, v) => reads(c, r) || v.iter().any(|x| x.1.iter().any(|n| occurs(n, r))), N::Ret(Some(e)) | N::Lost(e) => reads(e, r), _ => false } }
/// Mark where a variable can be declared together with its first value. False if it needs a line of its own.
fn declare(v: &mut [N], r: Reg, fors: &mut HashSet<Reg>) -> bool {
    let at: Vec<usize> = (0..v.len()).filter(|&i| occurs(&v[i], r)).collect(); let Some(&i) = at.first() else { return true };
    if at.len() == 1 { match &mut v[i] {
        N::If(c, a, b) if !reads(c, r) => { let (x, y) = (a.iter().any(|n| occurs(n, r)), b.iter().any(|n| occurs(n, r))); if x != y { return declare(if x { a } else { b }, r, fors) } }
        N::Loop(c, b) if c.as_ref().is_none_or(|c| !reads(c, r)) => return declare(b, r, fors), N::Do(b, c) if !reads(c, r) => return declare(b, r, fors),
        N::For(Some(d), ..) if matches!(&**d, D::Let(q, _) if *q == r) => { fors.insert(r); return true }
        N::For(d, c, s, b) if !d.iter().any(|d| d_reads(d, r)) && !reads(c, r) && !d_reads(s, r) => return declare(b, r, fors),
        _ => {}
    } }
    if let N::S(d) = &v[i] && matches!(d, D::Let(q, _) | D::Call(Some(q), ..) if *q == r) && !d_reads(d, r) { v[i] = N::Dl(d.clone()); return true }
    false
}
impl<'a> Gen<'a> {
    /// Is the result better read as a signed number?
    fn sign(&mut self) {
        if self.retty.k == Kd::Int && self.retty.w >= 4 && !self.retty.s { let v: Vec<E> = self.d.b.iter().filter_map(|b| if let End::Ret(Some(e)) = &b.end { Some(e.clone()) } else { None }).collect(); let w = self.retty.w; let keep = (self.helpers.clone(), self.d.lost.clone(), self.calls.clone()); let t: Vec<Option<X>> = v.iter().map(|e| self.raw(e)).collect(); (self.helpers, self.d.lost, self.calls) = keep; if t.iter().flatten().count() > 0 && t.iter().flatten().all(|x| x.2.k == Kd::Bool || x.2.k == Kd::Int && x.2.s && (x.2.w == w || x.2.sx || x.2.w < w && w == 4)) { self.retty.s = true } }
    }
    /// What the program finds at an address once it is loaded, for the surroundings of a table.
    fn near(&self, at: u64, n: u8) -> u64 {
        let f = self.e.fixups(); let f = &f[f.partition_point(|x| x.0 < at.saturating_sub(self.z as u64 - 1))..f.partition_point(|x| x.0 < at.saturating_add(n as u64))];
        let mut o = 0u64;
        for i in 0..n as u64 { let q = at.wrapping_add(i); let b = f.iter().find_map(|(p, v)| match v { crate::elf::Fix::Ptr(x) if q >= *p && q - p < self.z as u64 => Some(x >> (if self.e.be { self.z as u64 - 1 - (q - p) } else { q - p } * 8) & 255), _ => None }).unwrap_or_else(|| self.d.read(q, 1).unwrap_or(0)); o |= b << (if self.e.be { n as u64 - 1 - i } else { i } * 8) }
        o
    }
    /// The program's data that the code uses.
    fn data(&mut self, code: &str, ext: &mut String) {
        // A table has to be there if something within it is used.
        let holders: HashSet<u64> = self.objs.iter().filter(|(_, x)| self.own || code.contains(&x.name)).filter_map(|(a, _)| self.within(*a)).map(|x| x.0).collect();
        let mut told: HashSet<u64> = HashSet::default();
        for (a, x) in self.objs.clone() {
            if !self.own && !code.contains(&x.name) && !holders.contains(&a) { continue } told.insert(a);
            if !self.image && let Some((c, off)) = self.within(a) { let _ = writeln!(ext, "{}", self.inside_of(a, &x, c, off)); continue }
            let (k, n) = self.kind(a); let t = if x.float { if n == 4 { "float".to_string() } else { "double".into() } } else { format!("uint{}_t", n * 8) };
            if self.image { let _ = match k { None => writeln!(ext, "#define {} (*({t} *)(image + {a:#x}))", x.name), Some(_) => writeln!(ext, "#define {} (({t} *)(image + {a:#x}))", x.name) }; continue }
            if n < self.z && k.is_none() && self.e.fixups().binary_search_by_key(&a, |x| x.0).is_ok() { let t = format!("{} is part of an address, which changes with every start", x.name); if !self.d.lost.contains(&t) { self.d.lost.push(t) } }
            let fixed = self.e.read_only(a); let c = if fixed { "const " } else { "" };
            let (bytes, sure) = self.extent(a, &x); let len = if sure { bytes.div_ceil(n as u64) } else { 0 };
            // A table whose end is not known runs up to the next thing the code names. For reading, end it where another kind of entry begins.
            let bytes = if sure || self.own || a % self.z as u64 != 0 { bytes } else { let z = self.z as u64; let f = self.e.fixups(); let t = facts::Text::new(self.e);
                let sort = |at: u64| -> u8 { match f.binary_search_by_key(&at, |x| x.0).ok().map(|i| &f[i].1) { Some(crate::elf::Fix::Ptr(p)) => if self.e.is_code(if self.e.arch == crate::elf::Arch::Arm { p & !1 } else { *p }) { 1 } else if self.e.read_only(*p) && t.short(*p).is_some() { 2 } else { 3 }, Some(_) => 4, None => 0 } };
                if sort(a) != 0 { let k = (1..bytes / z).take_while(|i| sort(a + i * z) == sort(a)).count() as u64 + 1; let null = a + k * z + z <= a + bytes && sort(a + k * z) == 0 && self.d.read(a + k * z, self.z) == Some(0);
                    // Records, such as a name and a function in turn: as long as they go on in the same pattern.
                    if k == 1 { let n = (2..5u64).find(|n| (n + 1) * z < bytes && (0..*n).all(|j| sort(a + j * z) == sort(a + (n + j) * z)) && (1..*n).any(|j| sort(a + j * z) != sort(a))); if let Some(n) = n { let mut m = 0; while (m + 1) * n * z <= bytes && (0..n).all(|j| sort(a + j * z) == sort(a + (m * n + j) * z)) { m += 1 } let end = m * n * z; if end + n * z <= bytes && (0..n).all(|j| sort(a + end + j * z) == 0 && self.d.read(a + end + j * z, self.z) == Some(0)) { end + n * z } else { end } } else { bytes } } else { (k + null as u64) * z } } else { bytes } };
            // Addresses inside the data are written as what they point to.
            let outer: Vec<(u64, String)> = { let f = self.e.fixups(); f[f.partition_point(|x| x.0 < a)..f.partition_point(|x| x.0 < a + bytes)].iter().filter_map(|(at, v)| if let crate::elf::Fix::Import { name, weak: false, add: 0 } = v { Some((*at, name.clone())) } else { None }).collect() };
            let holds: Vec<(u64, u64)> = { let f = self.e.fixups(); f[f.partition_point(|x| x.0 < a)..f.partition_point(|x| x.0 < a + bytes)].iter().filter_map(|(at, v)| if let crate::elf::Fix::Ptr(p) = v { Some((*at, *p)) } else { None }).collect() };
            if !(holds.is_empty() && outer.is_empty()) && bytes >= self.z as u64 && a % self.z as u64 == 0 && holds.iter().all(|h| h.0 % self.z as u64 == 0) && (self.own || fixed && bytes <= 8192) {
                let z = self.z as u64; let w = tyname(int(self.z, false)); let mut v = vec![]; let mut before = String::new();
                // Among texts, a very short one is a text as well.
                let wordy = { let t = facts::Text::new(self.e); holds.iter().filter(|h| t.c(h.1).is_some_and(|t| !t.is_empty())).count() * 2 >= holds.len() };
                let p = if k.is_some() { ahead(bytes, fixed) } else { 0 }; let near = |g: &Self, at: u64| num(g.near(at, z as u8), z as u8, false); for i in (0..p).rev() { v.push(near(self, a.wrapping_sub((i + 1) * z))) }
                for i in 0..bytes.div_ceil(z) { let at = a + i * z; v.push(match holds.iter().find(|h| h.0 == at) {
                    Some((_, p)) => { let q = if self.e.arch == crate::elf::Arch::Arm { p & !1 } else { *p };
                        if self.e.is_code(q) { if self.sigs.contains_key(&q) || q == self.d.f.start { let n = fname(&self.syms, q); let _ = writeln!(before, "{};", self.sig(q).text(&n, None)); format!("({w}){n}") } else { let n = fname(&self.syms, q); if self.own && !PAD.with(|p| p.get()) { self.d.lost.push(format!("the function {n}, reached through a table")); format!("0 /* {n} */") } else { let _ = writeln!(before, "extern {w} {n}();"); format!("({w}){n}") } } }
                        else if let Some(t) = facts::Text::new(self.e).c(*p).filter(|t| (!t.is_empty() || self.e.read_only(*p)) && self.objs.get(p).is_none_or(|o| !self.own && o.acc.is_empty() && !o.indexed)).or_else(|| facts::Text::new(self.e).short(*p).filter(|t| wordy && !t.is_empty() && self.e.read_only(*p) && !self.objs.contains_key(p)).map(|t| t.into())) { format!("({w}){}", quote(&t)) }
                        else if !self.own && self.objs.contains_key(p) && !told.contains(p) { format!("{p:#x} /* {} */", self.objs[p].name) }
                        else if self.objs.contains_key(p) && (self.own || code.contains(&self.objs[p].name)) { let o = self.objs[p].clone(); { let (b, sure) = self.extent(*p, &o); if self.own { let _ = writeln!(before, "{}", self.head(*p, &o, b, sure)); } } format!("({w}){}{}", if self.kind(*p).0.is_none() { "&" } else { "" }, o.name) }
                        else if let Some(s) = self.syms.get(p) { format!("{p:#x} /* {} */", s.0) } else { format!("{p:#x}") } }
                    None => if let Some((_, n)) = outer.iter().find(|o| o.0 == at) { let s = self.outside(n); for h in self.helpers.clone() { if let Some(n) = h.strip_prefix('!') { let _ = if let Some(n) = n.strip_prefix('@') { writeln!(before, "extern uint8_t {n}[];") } else { writeln!(before, "extern uint64_t {n}();") }; } } format!("({w}){s}") } else { num(self.d.read(at, self.z).unwrap_or(0), self.z, false) } }) }
                for i in 0..p { v.push(near(self, a + (bytes.div_ceil(z) + i) * z)) }
                let mut t2 = String::new(); let mut line = String::new(); for x in &v { if line.len() + x.len() > 108 && !line.is_empty() { let _ = writeln!(t2, "    {}", line.trim_end()); line.clear() } let _ = write!(line, "{x}, "); } let _ = writeln!(t2, "    {}", line.trim_end().trim_end_matches(','));
                ext.push_str(&before); let _ = writeln!(ext, "static {c}{w} {}_[{}] = {{{}\n{t2}}};", x.name, v.len(), if sure || self.own { "" } else { "  // where it ends is a guess" }); let _ = match k { None => writeln!(ext, "#define {} (*({c}{t} *){}_)", x.name, x.name), Some(_) => writeln!(ext, "#define {} (({c}{t} *){})", x.name, front(&x.name, p)) };
                continue;
            }
            let show = |g: &Self, i: u64| g.d.read(a + i * n as u64, n).map(|v| if x.float { if n == 4 { format!("{:?}f", f32::from_bits(v as u32)) } else { format!("{:?}", f64::from_bits(v)) } } else { num(v, n, false) });
            let _ = match k {
                None => match show(&self, 0).filter(|_| fixed) { Some(v) => writeln!(ext, "static const {t} {} = {v};", x.name), None if self.own => writeln!(ext, "static {t} {} = {};", x.name, show(&self, 0).unwrap_or("0".into())), None => writeln!(ext, "extern {t} {};{}", x.name, show(&self, 0).filter(|v| v != "0").map_or(String::new(), |v| format!("  // starts as {v}"))) },
                Some(_) => {
                    // For a comparison with the original, what follows a table matters too: random inputs read past its end.
                    let p = ahead(bytes, fixed); if p > 0 && (self.own || bytes <= if sure { 8192 } else { 1024 }) {
                        let v: Vec<String> = (0..padded(bytes, n, fixed).div_ceil(n as u64) + p).map(|i| { let q = self.near(a.wrapping_sub(p * n as u64).wrapping_add(i * n as u64), n); if x.float { if n == 4 { format!("bits_float({q:#x}u)") } else { format!("bits_double({q:#x}ULL)") } } else { num(q, n, false) } }).collect();
                        if x.float { let u = if n == 4 { "uint32_t" } else { "uint64_t" }; let v: Vec<String> = v.iter().map(|s| s[s.find('(').unwrap() + 1..s.len() - 1].to_string()).collect(); let _ = writeln!(ext, "static const {u} {}_[{}] = {{ {} }};\n#define {} ((const {t} *){})", x.name, v.len(), v.join(", "), x.name, front(&x.name, p)); }
                        else { let _ = writeln!(ext, "static {c}{t} {}_[{}] = {{ {} }};\n#define {} {}", x.name, v.len(), v.join(", "), x.name, front(&x.name, p)); }
                        continue
                    }
                    let bytes = padded(bytes, n, fixed);
                    let whole = if self.own && bytes <= 65536 || fixed && bytes <= if sure { 8192 } else { 1024 } { (0..bytes.div_ceil(n as u64)).map(|i| show(&self, i).or(self.own.then(|| "0".to_string()))).collect::<Option<Vec<String>>>().filter(|v| !v.is_empty()) } else { None };
                    if let Some(v) = whole {
                        let one = v.join(", ");
                        if v.iter().all(|x| x == "0") { writeln!(ext, "static {c}{t} {}[{}];", x.name, v.len()) } else if one.len() < 100 { writeln!(ext, "static {c}{t} {}[{}] = {{ {one} }};{}", x.name, v.len(), if sure { "" } else { "  // may be longer than needed" }) }
                        else { let mut t2 = String::new(); let mut line = String::new(); for x in &v { if line.len() + x.len() > 108 { let _ = writeln!(t2, "    {}", line.trim_end()); line.clear() } let _ = write!(line, "{x}, "); } let _ = writeln!(t2, "    {}", line.trim_end().trim_end_matches(',')); writeln!(ext, "static {c}{t} {}[{}] = {{{}\n{t2}}};", x.name, v.len(), if sure { "" } else { "  // may be longer than needed" }) }
                    } else { let head: Option<Vec<String>> = (0..if len > 0 { len.min(8) } else { 6 }).map(|i| show(&self, i)).collect(); writeln!(ext, "extern {c}{t} {}[{}];{}", x.name, if len > 0 { len.to_string() } else { String::new() }, head.filter(|h| h.iter().any(|v| v != "0")).map_or(String::new(), |h| format!("  // {}{}", h.join(", "), if len > 8 || len == 0 { ", ..." } else { "" }))) }
                }
            };
        }
    }
    fn write(&mut self, mut body: Vec<N>) -> Out {
        let vars: Vec<Reg> = { let mut s = HashSet::default(); for b in &self.d.b { for x in &b.d { if let D::Let(v, _) | D::Call(Some(v), ..) = x { s.insert(*v); } } } let mut v: Vec<Reg> = s.into_iter().filter(|v| !self.v[v].param).collect(); v.sort_by(|a, b| { let k = |s: &str| (s.len(), s.to_string()); k(&self.v[a].name).cmp(&k(&self.v[b].name)) }); v };
        let top: Vec<Reg> = vars.iter().copied().filter(|v| body.iter().any(|n| occurs(n, *v)) && (!self.labels.is_empty() || !declare(&mut body, *v, &mut self.fordecl))).collect();
        let mut code = String::new();
        self.nodes(&body, 1, &mut code);
        let mut o = String::new();
        // Everything the body turned out to need.
        let mut ext = String::new();
        let names: Vec<String> = self.helpers.iter().filter(|h| !h.starts_with('!')).cloned().collect();
        if self.bodies.values().any(|b| b.contains("bits_float(") || b.contains("float_bits(")) { self.helpers.insert("bits_float".into()); self.helpers.insert("float_bits".into()); } if self.bodies.values().any(|b| b.contains("bits_double(") || b.contains("double_bits(")) { self.helpers.insert("bits_double".into()); self.helpers.insert("double_bits".into()); }
        let mut hs = String::new(); for h in self.helpers.iter().filter(|h| !h.starts_with('!')) { match helper_c(h) { Some(t) => hs.push_str(&t), None => self.d.lost.push(format!("operation {h}")) } } let _ = names;
        if self.bodies.values().any(|b| b.contains("lane(")) { hs.push_str("static inline uint64_t lane(const uint64_t *v, int w, int i) { return v[i * w / 8] >> (i * w % 8 * 8) & (w == 8 ? ~0ULL : (1ULL << w * 8) - 1); }\nstatic inline int64_t slane(const uint64_t *v, int w, int i) { int s = 64 - w * 8; return (int64_t)(lane(v, w, i) << s) >> s; }\n") }
        if self.bodies.values().any(|b| b.contains("sqrt") || b.contains("fma") || b.contains("fmin")) { self.headers.insert("math.h"); }
        for b in self.bodies.values() { hs.push_str(b) }
        if hs.contains("memcpy") { self.headers.insert("string.h"); }
        if code.contains("NULL") && !self.headers.iter().any(|h| matches!(*h, "stdio.h" | "stdlib.h" | "string.h")) { self.headers.insert("stddef.h"); }
        for h in &self.helpers { if let Some(n) = h.strip_prefix("!@") { let _ = writeln!(ext, "extern uint8_t {n}[];"); } else if let Some(n) = h.strip_prefix('!') { let s = dec::libc_text(n); let t = |c: char| match c { 'p' => "void *", 'd' => "double", 'f' => "float", 'v' | 'x' => "void", 'w' => "int", _ => "uint64_t" }; if let Some(s) = s { let r = t(s.chars().next().unwrap()); let a: Vec<&str> = s[1..].chars().filter(|c| *c != '.').map(t).collect(); let _ = writeln!(ext, "extern {r}{}{n}({}{});", if r.ends_with('*') { "" } else { " " }, if a.is_empty() && !s.ends_with('.') { "void".into() } else { a.join(", ") }, if s.ends_with('.') { ", ..." } else { "" }); } else { let _ = writeln!(ext, "extern uint64_t {n}();"); } } }
        for a in self.calls.clone() { if a == self.d.f.start || self.sigs.contains_key(&a) { continue } let n = fname(&self.syms, a); let _ = writeln!(ext, "extern {};", self.sig(a).text(&n, None)); }
        if !self.own { self.data(&code, &mut ext) }
        let name = fname(&self.syms, self.d.f.start);
        let names: Vec<String> = self.d.params.iter().map(|p| self.v[&p.0].name.clone()).collect();
        let _ = writeln!(o, "{} {{", self.own_sig().text(&name, Some(&names)));
        // Neighbours on the stack stay neighbours: a function that gets the address of one may go on into the next.
        { let mut v = self.d.bufs.clone(); v.sort_by_key(|b| b.at); let mut i = 0; while i < v.len() { let mut j = i + 1; while j < v.len() && v[j].at == v[j - 1].at + v[j - 1].len { j += 1 }
            let end = v[j - 1].at + v[j - 1].len.max(1); let used: Vec<i64> = v[i..j].iter().map(|b| b.at).filter(|a| code.contains(&bufname(*a))).collect();
            if let [a] = used[..] { let _ = writeln!(o, "    _Alignas(16) uint8_t {}[{}];", bufname(a), end - a); }
            else if let Some(a) = used.first() { let f = bufname(*a).replacen("buf_", "frame_", 1).replacen("stack_", "frame_up_", 1); let _ = writeln!(o, "    _Alignas(16) uint8_t {f}[{}];", end - a); let _ = writeln!(o, "    uint8_t {};", used.iter().map(|b| format!("*const {} = {f}{}", bufname(*b), if b == a { String::new() } else { format!(" + {}", b - a) })).collect::<Vec<_>>().join(", ")); }
            i = j } }
        let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for v in top { let x = &self.v[&v]; by.entry(tyname(x.ty)).or_default().push(x.name.clone()); }
        for (t, n) in &by { let _ = if let Some(b) = t.strip_suffix('*') { writeln!(o, "    {b}{};", n.iter().map(|x| format!("*{x}")).collect::<Vec<_>>().join(", ")) } else { writeln!(o, "    {t} {};", n.join(", ")) }; }
        let mut old: BTreeSet<String> = BTreeSet::new(); for w in code.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') { if w.starts_with("old_") { old.insert(w.into()); } } for x in old { let _ = writeln!(o, "    uint64_t {x} = 0;  // whatever this register held before the call"); }
        if !by.is_empty() || !self.d.bufs.is_empty() && code.contains("buf_") { o.push('\n') }
        o.push_str(&code); o.push_str("}\n");
        self.d.lost.sort(); self.d.lost.dedup();
        // One string for each definition, so that several functions can share them.
        let mut helpers: Vec<String> = vec![]; for l in hs.split_inclusive('\n') { if l.starts_with("static") || l.starts_with("typedef") || l.starts_with("#") || helpers.is_empty() { helpers.push(l.into()) } else { helpers.last_mut().unwrap().push_str(l) } }
        let mut decls: Vec<String> = vec![]; for l in ext.split_inclusive('\n') { if l.starts_with(|c: char| c.is_ascii_alphabetic() || c == '#') || decls.is_empty() { decls.push(l.into()) } else { decls.last_mut().unwrap().push_str(l) } }
        let mut full = String::new(); if self.headers.contains("!gnu") { full += "#define _GNU_SOURCE\n" } for h in ["stdint.h"].iter().chain(self.headers.iter().filter(|h| **h != "!gnu")) { let _ = writeln!(full, "#include <{h}>"); }
        full.push('\n'); full.push_str(&hs); if !hs.is_empty() { full.push('\n') } full.push_str(&ext); if !ext.is_empty() { full.push('\n') } full.push_str(&o);
        Out { name: name.clone(), headers: self.headers.clone(), helpers, decls, body: o, code: once(full), gaps: self.d.lost.clone(), calls: self.calls.iter().copied().collect(), ret: self.retty.w, proto: self.d.proto }
    }
    fn nodes(&mut self, v: &[N], n: usize, o: &mut String) {
        let pad = "    ".repeat(n);
        for (i, x) in v.iter().enumerate() {
            match x {
                N::S(d) => { let s = self.stmt(d, None); if s.strip_suffix(';').and_then(|s| s.split_once(" = ")).is_some_and(|(a, b)| a == b) { continue } let _ = writeln!(o, "{pad}{s}"); }
                N::Dl(d) => { let (D::Let(r, _) | D::Call(Some(r), ..)) = d else { continue }; let t = self.v[r].ty; let s = self.stmt(d, Some(t)); let _ = writeln!(o, "{pad}{s}"); }
                N::If(c, a, b) => { self.test(c, a, b, &pad, n, o); o.push('\n') }
                N::Loop(None, b) => { let _ = writeln!(o, "{pad}for (;;) {{"); self.nodes(b, n + 1, o); let _ = writeln!(o, "{pad}}}"); }
                N::Loop(Some(c), b) => { let c = self.cond(c).0; if b.is_empty() { let _ = writeln!(o, "{pad}while ({c}) {{}}"); continue } let _ = writeln!(o, "{pad}while ({c}) {{"); self.nodes(b, n + 1, o); let _ = writeln!(o, "{pad}}}"); }
                N::Do(b, c) => { let _ = writeln!(o, "{pad}do {{"); self.nodes(b, n + 1, o); let c = self.cond(c).0; let _ = writeln!(o, "{pad}}} while ({c});"); }
                N::For(a, c, s, b) => { let a = a.as_ref().map(|d| { let t = if let D::Let(r, _) = &**d && self.fordecl.contains(r) { Some(self.v[r].ty) } else { None }; self.stmt(d, t).trim_end_matches(';').to_string() }).unwrap_or_default(); let c = self.cond(c).0; let s = self.stmt(s, None).trim_end_matches(';').to_string(); let _ = writeln!(o, "{pad}for ({a}; {c}; {s}) {{"); self.nodes(b, n + 1, o); let _ = writeln!(o, "{pad}}}"); }
                N::Switch(c, cs) => {
                    let w = self.width(c).max(1); let x = self.ex(c); let s = self.conv(x, w.max(4), None); let _ = writeln!(o, "{pad}switch ({}) {{", s.0);
                    for (k, b) in cs { let mut l = String::new(); for (i, x) in k.iter().enumerate() { if i > 0 { l.push(if i % 8 == 0 { '\n' } else { ' ' }); if i % 8 == 0 { l.push_str(&pad) } } let _ = write!(l, "case {}:", if w == 1 { ch(*x).unwrap_or(x.to_string()) } else { x.to_string() }); } let _ = writeln!(o, "{pad}{l}{}", if matches!(b.iter().find(|n| !matches!(n, N::Label(_))), Some(N::Dl(_)) | None) { ";" } else { "" }); self.nodes(b, n + 1, o) }
                    let _ = writeln!(o, "{pad}}}");
                }
                N::Goto(k) => { let _ = writeln!(o, "{pad}goto L{k};"); }
                N::Label(k) => if self.labels.contains(k) { let _ = writeln!(o, "{}L{k}:;", "    ".repeat(n - 1)); },
                N::Break => { let _ = writeln!(o, "{pad}break;"); } N::Continue => { if i + 1 < v.len() || n > 1 { let _ = writeln!(o, "{pad}continue;"); } }
                N::Ret(None) => { let _ = writeln!(o, "{pad}return;"); } N::Ret(Some(e)) => { let t = self.retty; if t.w == 0 { let _ = writeln!(o, "{pad}return;"); } else { let s = self.fit(e, t); let _ = writeln!(o, "{pad}return {s};"); } }
                N::Stop => { if !matches!(i.checked_sub(1).map(|k| &v[k]), Some(N::S(D::Call(..)))) { let _ = writeln!(o, "{pad}__builtin_trap();"); } }
                N::Lost(e) => { let s = self.ex(e); self.d.lost.push("a computed jump".into()); let _ = writeln!(o, "{pad}__builtin_trap();  // jumps to {}", s.0); }
            }
        }
    }
    fn test(&mut self, c: &E, a: &[N], b: &[N], pad: &str, n: usize, o: &mut String) {
        let s = self.cond(c).0; let _ = writeln!(o, "{pad}if ({s}) {{"); self.nodes(a, n + 1, o);
        if b.is_empty() { let _ = write!(o, "{pad}}}"); return }
        if let [N::If(c2, a2, b2)] = b { let _ = write!(o, "{pad}}} else "); let mut t = String::new(); self.test(c2, a2, b2, pad, n, &mut t); o.push_str(t.trim_start()); return }
        let _ = writeln!(o, "{pad}}} else {{"); self.nodes(b, n + 1, o); let _ = write!(o, "{pad}}}");
    }
}

/// Hidden, for testing: a C program that checks every vector helper against the sandbox's own arithmetic.
pub fn vector_test() -> String {
    use Vf::*;
    let mut ops: Vec<Vf> = vec![And, Bic, Or, Orn, Eor, Bsl, Bit, Bif, Add, Sub, Mul, Mla, Mls, Neg, Abs, Not, Rbit, Cnt, Clz, Cls, Tst, Eq, AddP, Pmul, Gt0, Ge0, Eq0, Le0, Lt0, Rev(2), Rev(4), Rev(8), Xtn, QXtun, Shll, AddHn, SubHn, AddV, Sri, ShlI, Sli, Shrn, RShrn, QShrun, Uzp1, Uzp2, Trn1, Trn2, Zip1, Zip2, Ext, Tbl(1), Tbl(2), Tbx(1), Dup, Ins(0), Ins(1), DupG, InsG(1), FAdd, FSub, FMul, FDiv, FMla, FMls, FAddP, FAbd, FEq, FGe, FGt, FNeg, FAbs, FGt0, FGe0, FEq0, FLe0, FLt0, CvtSF, CvtUF];
    for s in [true, false] { ops.extend([HAdd(s), RHAdd(s), QAdd(s), QSub(s), Gt(s), Ge(s), Shl(s), Max(s), Min(s), Abd(s), Aba(s), MaxP(s), MinP(s), AddLP(s), AdaLP(s), QXtn(s), AddL(s), AddW(s), SubL(s), SubW(s), AbaL(s), AbdL(s), MlaL(s), MlsL(s), MulL(s), AddLV(s), MaxV(s), MinV(s), ShrI(s), SraI(s), RShrI(s), RSraI(s), QShrn(s), ShllI(s)]) }
    let mut z = 0x9e37_79b9_7f4a_7c15u64; let mut rnd = || { z ^= z << 13; z ^= z >> 7; z ^= z << 17; z };
    let (mut o, mut main) = (String::from("#include <stdint.h>\n#include <string.h>\n#include <stdio.h>\n#include <math.h>\n"), String::new()); let mut done = HashSet::default();
    for h in ["float_bits", "bits_float", "double_bits", "bits_double"] { o += &helper_c(h).unwrap(); }
    o += "static inline uint64_t lane(const uint64_t *v, int w, int i) { return v[i * w / 8] >> (i * w % 8 * 8) & (w == 8 ? ~0ULL : (1ULL << w * 8) - 1); }\nstatic inline int64_t slane(const uint64_t *v, int w, int i) { int s = 64 - w * 8; return (int64_t)(lane(v, w, i) << s) >> s; }\n";
    for op in ops { for w in [1u8, 2, 4, 8] { for n in [8u8, 16] { for top in [false, true] { for imm in [0u64, 1, 3] {
        let fl = format!("{op:?}").starts_with('F') || matches!(op, CvtSF | CvtUF); if fl && w < 4 { continue }
        let v = Vo { op, w, n, d: 2, a: 0, b: 1, imm: if matches!(op, Dup | Ins(_)) { imm % (16 / w as u64) } else if matches!(op, Ext) { imm + 2 } else { imm } | (top as u64) << 63 };
        for _ in 0..3 {
            let mut g = || { let x = (rnd() as u128) << 64 | rnd() as u128; if fl { if w == 4 { (0..4).fold(0u128, |a, i| a | (((x >> (i * 32)) as i16 as f32 / 8.0).to_bits() as u128) << (i * 32)) } else { ((x as i16 as f64 / 8.0).to_bits() as u128) | (((x >> 64) as i16 as f64 / 8.0).to_bits() as u128) << 64 } } else { x } };
            let (mut a, mut b, c) = (g(), g(), g()); if n == 8 { a &= u64::MAX as u128; b &= u64::MAX as u128 }
            if w == 8 && matches!(op, Shll | ShllI(_) | AddL(_) | AddW(_) | SubL(_) | SubW(_) | AbaL(_) | AbdL(_) | MlaL(_) | MlsL(_) | MulL(_) | AddLP(_) | AdaLP(_) | AddLV(_) | Xtn | QXtn(_) | QXtun | Shrn | RShrn | QShrn(_) | QShrun | AddHn | SubHn) { continue }
            let Some(want) = std::panic::catch_unwind(|| crate::ir::vec(&v, a, b, c)).ok().flatten() else { continue };
            for up in [false, true] { if up && n == 8 { continue }
                let (name, args) = lanes(&v, up); let Some(body) = vec_c(&v, up, &name) else { if done.insert(format!("{op:?}{w}")) { main += &format!("    puts(\"none {op:?} {w} {n}\");\n") } continue };
                if done.insert(name.clone()) { o += &body }
                let six = [a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64, c as u64, (c >> 64) as u64]; let t: Vec<String> = args.iter().map(|i| format!("{:#x}ULL", six[*i])).collect(); let want = if up { (want >> 64) as u64 } else { want as u64 };
                main += &format!("    {{ uint64_t r = {name}({}); if (r != {want:#x}ULL) printf(\"WRONG {op:?} w{w} n{n} imm{imm} top{top} {name} %llx want {want:x}\\n\", (unsigned long long)r); }}\n", t.join(", "));
            }
        }
    } } } } }
    format!("{o}int main(void) {{\n{main}    return 0;\n}}\n")
}
