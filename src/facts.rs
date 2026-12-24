//! Turn "function at 0x4021a0" into something a reader can use. Every label says where it came
//! from; anything without evidence is reported as unknown rather than guessed at.
use crate::algo; use crate::{elf::{Elf, Fix, Func}, isa::{self, Flow}, know::{Known, MIN_BYTES, Notes}, print, scan::{self, Kind}};
use std::{borrow::Cow, collections::{BTreeMap}, fmt::Write as _};
use crate::fast::{HashMap};

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Src { Vector, Symbol, Note, Learned, Assert, Table, Thunk, Piece }
impl Src {
    pub fn text(self) -> &'static str {
        match self { Src::Vector => "the chip's interrupt table", Src::Symbol => "symbol table", Src::Note => "your notes", Src::Learned => "same code seen with symbols", Src::Assert => "probably, from its assert text", Src::Table => "a name table in the file", Src::Thunk => "only jumps to a named function", Src::Piece => "split-off part of a named function" }
    }
}
#[derive(Default)]
pub struct Fact {
    pub name: Option<(String, Src)>,
    pub why: String,
    pub source: Option<String>,
    pub strings: Vec<String>,
    pub imports: Vec<u32>,
    pub calls: Vec<u64>,
    pub print: u128,
    pub callers: u32,
    pub piece_of: Option<usize>,
    pub probably: Option<String>,
    /// Known algorithms whose tables or numbers it uses.
    pub uses: Vec<&'static str>,
}
/// `inferred` holds names ERE worked out even where a symbol overrules them, so they can be graded.
pub struct Facts { pub inferred: Vec<(usize, String, Src)>, pub funcs: Vec<Func>, pub facts: Vec<Fact> }

fn printable(b: &[u8]) -> Option<&str> {
    let s = std::str::from_utf8(b).ok()?;
    (s.chars().count() >= 4 && s.chars().all(|c| !c.is_control() || matches!(c, '\n' | '\t' | '\r'))).then_some(s)
}
pub struct Text<'a> { e: &'a Elf }
impl<'a> Text<'a> {
    pub fn new(e: &'a Elf) -> Self { Text { e } }
    fn data(&self, a: u64, n: u64) -> Option<&'a [u8]> {
        let s = self.e.segs.iter().find(|s| a >= s.va && a - s.va < s.len as u64)?;
        // Some linkers keep constants beside the code; the code itself is never text.
        if s.exec && self.e.func_at(a).is_some() { return None }
        let o = s.off + (a - s.va) as usize;
        self.e.data.get(o..o + (n as usize).min(s.len - (a - s.va) as usize))
    }
    /// NUL-terminated text at `a`: ordinary, or the two-byte kind Windows uses.
    pub fn c(&self, a: u64) -> Option<Cow<'a, str>> {
        let b = self.data(a, 400)?;
        if let Some(s) = memchr::memchr(0, b).and_then(|n| printable(&b[..n])) { return Some(Cow::Borrowed(s)) }
        if b.len() < 10 || b[1] != 0 || b[3] != 0 || a & 1 != 0 { return None }
        let u: Vec<u16> = b.chunks_exact(2).map(|x| u16::from_le_bytes([x[0], x[1]])).take_while(|x| *x != 0).collect();
        if u.len() * 2 + 1 >= b.len() { return None }
        String::from_utf16(&u).ok().filter(|s| printable(s.as_bytes()).is_some()).map(Cow::Owned)
    }
    /// Like `c`, but a name in a table may be as short as one letter.
    fn c2(&self, a: u64) -> Option<&'a str> {
        let b = self.data(a, 100)?;
        std::str::from_utf8(&b[..memchr::memchr(0, b).filter(|&n| n > 0)?]).ok()
    }
    /// Text of any length at `a`, for places that are known to hold text.
    pub fn short(&self, a: u64) -> Option<&'a str> { self.c2(a).filter(|s| s.chars().all(|c| !c.is_control() || matches!(c, '\n' | '\t' | '\r'))) }
    pub fn sized(&self, a: u64, n: u64) -> Option<&'a str> {
        if !(4..=300).contains(&n) { return None }
        printable(self.data(a, n).filter(|b| b.len() as u64 == n)?)
    }
    /// A (pointer, length) pair in data, as Rust stores `&str`, format pieces and panic locations, and Go its strings.
    pub fn pair(&self, a: u64) -> Option<(&'a str, Option<u32>)> {
        let (o, p) = (self.e.off(a)?, self.e.arch.ptr());
        let n = self.e.word(o + p).ok()?;
        if !(4..=300).contains(&n) { return None }
        let s = self.sized(self.e.ptr_at(a)?, n)?;
        let (l, c) = (self.e.u32(o + 2 * p).ok()?, self.e.u32(o + 2 * p + 4).ok()?);
        Some((s, (s.ends_with(".rs") && (1..500_000).contains(&l) && (1..2000).contains(&c)).then_some(l)))
    }
}
fn source_file(s: &str) -> bool {
    s.len() < 200 && !s.contains([' ', '\n', '%', '*']) && [".c", ".cc", ".cpp", ".cxx", ".rs", ".go", ".h", ".hpp", ".cu", ".pyx"].iter().any(|x| s.len() > x.len() + 1 && s.ends_with(x))
}
pub fn identifier(s: &str) -> bool { s.len() > 2 && s.len() < 100 && !s.starts_with(|c: char| c.is_ascii_digit()) && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') }
/// `void foo::bar(int)` as written by __PRETTY_FUNCTION__, down to `foo::bar`.
fn pretty(s: &str) -> Option<String> {
    if identifier(s) { return Some(s.into()) }
    let head = &s[..s.find('(')?];
    let n = head.rsplit(' ').next()?.trim_start_matches(['*', '&']);
    (n.len() > 2 && !n.contains(['<', '>', '"'])).then(|| n.to_string())
}

/// Library calls every program makes; they say nothing about what a function is for.
fn boilerplate(n: &str) -> bool { matches!(n, "__stack_chk_fail" | "__stack_chk_guard" | "__cxa_finalize" | "__gmon_start__" | "__security_check_cookie" | "_guard_dispatch_icall" | "_guard_check_icall" | "__chk_fail") || n.starts_with("_ITM_") }

pub fn one(e: &Elf, t: &Text, f: Func, buf: &mut Vec<u8>) -> Fact {
    let (imp, at) = e.imports();
    let mut x = Fact::default();
    let mut lea: (u64, u8) = (0, 0); // last address taken, instructions left to pair a length with it
    let mut args = [0u64; 8]; // arguments last loaded with an address
    let (mut n, mut last, mut plain) = (0, None, true);
    let push = |v: &mut Vec<String>, s: &str| if v.len() < 24 && !v.iter().any(|y| y == s) { v.push(s.to_string()) };
    let learn = |v: &mut Vec<&'static str>, u: &'static str| if v.len() < 4 && !v.contains(&u) { v.push(u) };
    x.print = print::walk(e, f, buf, |i| {
        n += 1;
        if let Some(s) = i.set && !s.addr && let Some(u) = algo::number(s.val) { learn(&mut x.uses, u) }
        if e.arch.x86() && i.len >= 5 && let Some(b) = e.slice(i.next() - 4, i.next()) && let Some(u) = algo::number(u32::from_le_bytes(b.try_into().unwrap()) as u64) { learn(&mut x.uses, u) }
        if lea.1 > 0 { lea.1 -= 1; if let Some(s) = i.set && !s.addr && t.c(lea.0).is_none() && let Some(s) = t.sized(lea.0, s.val) { push(&mut x.strings, s); lea.1 = 0 } }
        if let Some(s) = i.set && s.addr { lea = (s.val, 3); if let Some(k) = isa::arg(e, s.reg) { args[k] = s.val } }
        last = matches!(i.flow, Flow::Jump | Flow::IndJump).then(|| i.refs().iter().find(|r| r.1 == Kind::Jump).map(|r| r.0)).flatten();
        plain &= matches!(i.flow, Flow::Next | Flow::Jump | Flow::IndJump);
        for &(a, k) in i.refs() {
            if k != Kind::Addr {
                if k != Kind::Branch && let Some(&m) = at.get(&a) {
                    if boilerplate(&imp[m as usize]) { continue }
                    if !x.imports.contains(&m) { x.imports.push(m) }
                    // __assert_fail(expression, file, line, function); on a Mac __assert_rtn(function, file, line, expression)
                    let who = match imp[m as usize].as_str() { "__assert_fail" | "__assert2" => 3, "__assert_rtn" => 0, _ => continue };
                    if let Some(s) = t.c(args[who]).and_then(|s| pretty(&s)) { x.name.get_or_insert((s, Src::Assert)); }
                    if let Some(s) = t.c(args[1]).filter(|s| source_file(s)) { x.source.get_or_insert(s.into()); }
                } else if a < f.start || a >= f.end { x.calls.push(a) }
                continue;
            }
            if let Some(o) = e.off(a) && let Some(u) = e.data.get(o..).and_then(algo::table_at) { learn(&mut x.uses, u) }
            if let Some(&m) = at.get(&a) { if !boilerplate(&imp[m as usize]) && !x.imports.contains(&m) { x.imports.push(m) } }
            else if let Some(s) = t.c(a) { if source_file(&s) { x.source.get_or_insert(s.into()); } else { push(&mut x.strings, &s) } }
            else if let Some((s, line)) = t.pair(a) {
                if let Some(l) = line {
                    // Library code is inlined everywhere; the program's own path is the better answer.
                    let own = |s: &str| !s.starts_with("/rustc/") && !s.contains("/registry/src/") && !s.starts_with("library/");
                    if x.source.as_deref().is_none_or(|o| own(s) && !own(o)) { x.source = Some(format!("{s}:{l}")) }
                } else { push(&mut x.strings, s) }
            }
        }
    }).unwrap_or(0);
    x.calls.sort_unstable();
    x.calls.dedup();
    if n <= 4 && plain && x.strings.is_empty() && let Some(a) = last {
        if let Some(&m) = at.get(&a) { x.name = Some((format!("{} (thunk)", imp[m as usize]), Src::Thunk)) }
        else if x.name.is_none() { x.why = format!("{a:x}") } // resolved to a name once all are known
    }
    x
}

pub fn all(e: &Elf) -> Facts {
    let funcs: Vec<Func> = e.funcs().iter().copied().filter(|f| !e.is_stub(f.start)).collect();
    let text = Text::new(e);
    e.imports();
    let mut facts: Vec<Fact> = (0..funcs.len()).map(|_| Fact::default()).collect();
    for (v, _) in scan::share(funcs.len(), 128, |r, (v, buf): &mut (Vec<(usize, Fact)>, Vec<u8>)| for i in r { v.push((i, one(e, &text, funcs[i], buf))) }) { for (i, f) in v { facts[i] = f } }
    let ix = |a: u64| funcs.binary_search_by_key(&a, |f| f.start).ok();
    // Names, best evidence first.
    let mut sym: HashMap<u64, String> = HashMap::default();
    e.symbols(|n, v, def| if def && v != 0 && n[0] != b'$' { sym.entry(v).or_insert_with(|| String::from_utf8_lossy(n).into_owned()); });
    if let Some(g) = e.go() { for (f, s) in g.funcs.iter().zip(&g.files) { if let (Some(i), Some(s)) = (ix(f.start), s) { facts[i].source = Some(s.clone()) } } }
    let (known, notes, id) = (Known::load(), Notes::load(), e.id());
    // Inlining copies an assert into other functions, so a name counts only if exactly one function claims it.
    let mut claims: HashMap<String, u32> = HashMap::default();
    for x in &facts { if let Some((n, Src::Assert)) = &x.name { *claims.entry(n.clone()).or_default() += 1 } }
    for x in &mut facts { if x.name.as_ref().is_some_and(|n| n.1 == Src::Assert && claims[&n.0] > 1) { x.name = None } }
    let mut inferred: Vec<(usize, String, Src)> = facts.iter().enumerate().filter_map(|(i, x)| x.name.as_ref().filter(|n| n.1 == Src::Assert).map(|n| (i, n.0.clone(), n.1))).collect();
    for (f, x) in funcs.iter().zip(&mut facts) {
        if let Some(n) = notes.get(&id, *f, x.print) { x.name = Some((n.name.clone(), Src::Note)); x.why = n.why.clone() }
        else if let Some(s) = sym.get(&f.start) { x.name = Some((s.clone(), if e.format == "raw image" { Src::Vector } else { Src::Symbol })) }
        else if f.end - f.start >= MIN_BYTES && let Some(s) = known.get(x.print) { x.name = Some((s.into(), Src::Learned)) }
    }
    for (i, n) in tables(e, &text, &funcs) { inferred.push((i, n.clone(), Src::Table)); if facts[i].name.is_none() { facts[i].name = Some((n, Src::Table)) } }
    for i in 0..facts.len() { for k in 0..facts[i].calls.len() { if let Some(j) = ix(facts[i].calls[k]) && j != i { facts[j].callers += 1 } } }
    let (mut set, mut thunks) = (vec![], vec![]);
    for i in 0..facts.len() {
        if facts[i].name.is_none() && !facts[i].why.is_empty() {
            let to = u64::from_str_radix(&facts[i].why, 16).ok().and_then(ix);
            if let Some((n, _)) = to.and_then(|j| facts[j].name.clone()) { thunks.push((i, (format!("{n} (thunk)"), Src::Thunk))) }
        }
        if facts[i].name.as_ref().is_none_or(|n| n.1 != Src::Note) { facts[i].why.clear() }
    }
    let ranges: Vec<(u64, u64)> = funcs.iter().map(|f| (f.start, f.end)).collect();
    for (piece, parent) in scan::parents(e, &ranges) {
        if let (Some(i), Some(j)) = (ix(piece), ix(parent)) && i != j && facts[i].name.is_none() {
            // The piece and its parent are one function, so evidence found in either describes both.
            let (s, src, im) = (facts[i].strings.clone(), facts[i].source.clone(), facts[i].imports.clone());
            let p = &mut facts[j];
            for x in s { if p.strings.len() < 24 && !p.strings.contains(&x) { p.strings.push(x) } }
            for u in facts[i].uses.clone() { if !facts[j].uses.contains(&u) { facts[j].uses.push(u) } } let p = &mut facts[j];
            for x in im { if !p.imports.contains(&x) { p.imports.push(x) } }
            if p.source.is_none() { p.source = src }
            facts[i].piece_of = Some(j);
            set.push((i, facts[j].name.as_ref().map(|n| (format!("{} (cold part)", n.0), Src::Piece))));
        }
    }
    for (i, n) in thunks { facts[i].name = Some(n) }
    for (i, n) in set { facts[i].name = n }
    let order: Vec<usize> = (0..facts.len()).filter(|&i| facts[i].piece_of.is_none()).collect();
    for (k, u) in neighbours(&facts, &order).into_iter().enumerate() { let x = &mut facts[order[k]]; if x.source.is_none() { x.probably = u } }
    Facts { inferred, funcs, facts }
}

/// Programs keep tables of (name, function): commands, methods, options. Reading them back
/// gives real names. A function listed under two different names is left alone.
fn tables(e: &Elf, t: &Text, funcs: &[Func]) -> HashMap<usize, String> {
    let mut m: HashMap<usize, Option<String>> = HashMap::default();
    let mut add = |name: u64, code: u64| {
        let Ok(i) = funcs.binary_search_by_key(&code, |f| f.start) else { return };
        let Some(s) = t.c2(name).filter(|s| s.len() < 64 && s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && s.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))) else { return };
        m.entry(i).and_modify(|o| if o.as_deref() != Some(s) { *o = None }).or_insert_with(|| Some(s.into()));
    };
    let p = e.arch.ptr() as u64;
    let thumb = !(e.arch == crate::elf::Arch::Arm) as u64;
    if e.pie && e.format != "PE" {
        for w in e.fixups().windows(2) { if let (Fix::Ptr(a), Fix::Ptr(b)) = (&w[0].1, &w[1].1) && w[1].0 == w[0].0 + p { add(*a, *b & (!0 << (1 - thumb))) } }
    } else {
        for s in e.segs.iter().filter(|s| !s.exec) {
            let mut last = 0;
            for o in (0..s.len.saturating_sub(p as usize - 1)).step_by(p as usize) { let v = e.word(s.off + o).unwrap_or(0); if last != 0 && v != 0 { add(last, v & (!0 << (1 - thumb))) } last = v }
        }
    }
    m.into_iter().filter_map(|(k, v)| Some((k, v?))).collect()
}
/// The file a function belongs to, without the line. Headers don't count: their code is inlined anywhere.
fn unit(x: &Fact) -> Option<&str> {
    let s = x.source.as_deref()?;
    let s = s.rsplit_once(':').map_or(s, |a| a.0);
    [".c", ".cc", ".cpp", ".cxx"].iter().any(|e| s.ends_with(e)).then_some(s)
}
/// C compilers emit a file's functions together. If the nearest located functions on both sides
/// come from the same file, what lies between them most likely does too.
fn neighbours(x: &[Fact], order: &[usize]) -> Vec<Option<String>> {
    // The nearest AGREE located functions on each side, all naming one file. One is not enough:
    // link-time inlining moves code between files, and `ere selftest` measures the difference.
    const AGREE: usize = 3;
    let side = |ks: &mut dyn Iterator<Item = usize>| {
        let mut out = vec![None; order.len()];
        let mut last: Vec<(&str, usize)> = vec![];
        for k in ks {
            if last.len() == AGREE && last.iter().all(|x| x.0 == last[0].0) { out[k] = Some((last[0].0, last[AGREE - 1].1)) }
            if let Some(u) = unit(&x[order[k]]) { if last.len() == AGREE { last.remove(0); } last.push((u, k)) }
        }
        out
    };
    let (before, after) = (side(&mut (0..order.len())), side(&mut (0..order.len()).rev()));
    before.into_iter().zip(after).map(|p| match p { (Some((a, i)), Some((b, j))) if a == b && j - i <= 24 => Some(a.to_string()), _ => None }).collect()
}

/// The name a programmer would recognise: C++ and Rust names are stored in a packed form.
pub fn demangle(s: &str) -> String {
    if s.starts_with("_R") || s.starts_with("_ZN") && s.ends_with('E') && s.len() > 20 && s[s.len() - 20..].starts_with("17h") { if let Ok(d) = rustc_demangle::try_demangle(s) { return format!("{d:#}") } }
    if s.starts_with("_Z") || s.starts_with("__Z") { if let Ok(d) = cpp_demangle::Symbol::new(s.strip_prefix("__Z").map_or(s.to_string(), |x| format!("_Z{x}"))) && let Ok(t) = d.demangle(&cpp_demangle::DemangleOptions::default()) { return t } }
    if s.starts_with('?') { if let Ok(d) = msvc_demangler::demangle(s, msvc_demangler::DemangleFlags::NAME_ONLY) { return d } }
    s.into()
}

const CAN: &[(&str, &[&str])] = &[
    ("network", &["WSASocket", "WSAConnect", "WSAStartup", "InternetOpen", "InternetConnect", "HttpSendRequest", "WinHttpOpen", "WinHttpSendRequest", "URLDownloadToFile", "nw_connection_create", "CFNetworkCopySystemProxySettings", "socket", "connect", "bind", "listen", "accept", "accept4", "send", "sendto", "sendmsg", "recv", "recvfrom", "recvmsg", "getaddrinfo", "gethostbyname", "SSL_connect", "curl_easy_perform"]),
    ("run programs", &["CreateProcess", "CreateProcessAsUser", "ShellExecute", "ShellExecuteEx", "WinExec", "NSTask", "execve", "execv", "execvp", "execvpe", "execl", "execlp", "posix_spawn", "posix_spawnp", "system", "popen", "fork", "vfork"]),
    ("load code", &["LoadLibrary", "LoadLibraryEx", "GetProcAddress", "VirtualProtect", "VirtualAlloc", "LdrLoadDll", "dlopen", "dlsym", "dlmopen", "mprotect", "memfd_create"]),
    ("change or delete files", &["DeleteFile", "MoveFile", "MoveFileEx", "WriteFile", "CopyFile", "RemoveDirectory", "SetFileAttributes", "unlink", "unlinkat", "rename", "renameat", "renameat2", "rmdir", "mkdir", "mkdirat", "ftruncate", "ftruncate64", "chmod", "fchmod", "chown", "symlink", "link"]),
    ("inspect or change other processes", &["OpenProcess", "WriteProcessMemory", "ReadProcessMemory", "CreateRemoteThread", "VirtualAllocEx", "NtUnmapViewOfSection", "QueueUserAPC", "CreateToolhelp32Snapshot", "SetWindowsHookEx", "task_for_pid", "mach_vm_write", "ptrace", "process_vm_readv", "process_vm_writev", "kill", "prctl"]),
    ("change privileges", &["AdjustTokenPrivileges", "OpenProcessToken", "ImpersonateLoggedOnUser", "AuthorizationExecuteWithPrivileges", "setuid", "setgid", "seteuid", "setresuid", "setgroups", "capset", "chroot", "unshare", "setns"]),
    ("encryption", &["CryptEncrypt", "CryptDecrypt", "BCryptEncrypt", "BCryptDecrypt", "CryptProtectData", "CryptUnprotectData", "CCCrypt", "EVP_EncryptInit_ex", "EVP_DecryptInit_ex", "EVP_DigestInit_ex", "AES_encrypt", "RSA_sign", "crypt", "getrandom", "getentropy"]),
    ("change system settings or start with the system", &["RegSetValue", "RegSetValueEx", "RegCreateKey", "RegCreateKeyEx", "CreateService", "StartService", "SMLoginItemSetEnabled"]),
    ("detect a debugger", &["IsDebuggerPresent", "CheckRemoteDebuggerPresent", "NtQueryInformationProcess", "OutputDebugString"]),
    ("read passwords or accounts", &["CredEnumerate", "CredRead", "LogonUser", "SecKeychainFindGenericPassword", "SecItemCopyMatching", "getpass", "getpwnam", "getpwnam_r", "getpwuid", "getspnam", "tcsetattr"]),
];

#[derive(PartialEq, Clone, Copy)]
pub enum Level { Named, Located, Described, Unknown }
impl Fact {
    pub fn level(&self) -> Level {
        if self.name.is_some() { Level::Named } else if self.source.is_some() || self.probably.is_some() { Level::Located } else if !self.strings.is_empty() || !self.imports.is_empty() || !self.uses.is_empty() { Level::Described } else { Level::Unknown }
    }
    pub fn line(&self, f: Func, imp: &[String]) -> String {
        let mut o = format!("{:#x} ", f.start);
        if let Some((n, s)) = &self.name { let _ = write!(o, "{} [{}]", clip(&demangle(n), 160), s.text()); } else { o.push('?') }
        if let Some(s) = &self.source { let _ = write!(o, " contains code from {s}"); } else if let Some(s) = &self.probably { let _ = write!(o, " probably from {s}"); }
        if !self.why.is_empty() { let _ = write!(o, " note: {}", self.why); }
        if !self.imports.is_empty() { let _ = write!(o, " calls {}", self.imports.iter().take(6).map(|&i| imp[i as usize].as_str()).collect::<Vec<_>>().join(", ")); }
        if !self.uses.is_empty() { let _ = write!(o, " uses {}", self.uses.join(", ")); }
        for s in self.strings.iter().take(3) { let _ = write!(o, " {}", crate::js(clip(s, 70).as_bytes())); }
        let _ = write!(o, " ({} bytes, {} callers)", f.end - f.start, self.callers);
        o
    }
}
pub fn clip(s: &str, n: usize) -> String { if s.chars().count() <= n { s.into() } else { s.chars().take(n).collect::<String>() + "…" } }

/// What the program can do, from the library functions its code calls: how many functions use each.
pub fn can(e: &Elf, x: &Facts) -> Vec<(&'static str, Vec<(usize, &'static str)>)> {
    let imp = &e.imports().0; CAN.iter().filter_map(|(what, list)| { let hit: Vec<(usize, &str)> = list.iter().filter_map(|n| { let i: Vec<u32> = imp.iter().enumerate().filter(|(_, m)| *m == n || (m.len() == n.len() + 1 && m.starts_with(n) && m.ends_with(['A', 'W']))).map(|m| m.0 as u32).collect(); let c = x.facts.iter().filter(|f| f.piece_of.is_none() && f.imports.iter().any(|k| i.contains(k))).count(); (c > 0).then_some((c, *n)) }).collect(); (!hit.is_empty()).then_some((*what, hit)) }).collect()
}
pub fn report(e: &Elf, path: &str, limit: usize) -> (String, f64) {
    let x = all(e);
    // A split-off piece is part of its parent: count it once, and its bytes with the parent.
    let whole = |i: usize| x.facts[i].piece_of.unwrap_or(i);
    let total = x.facts.iter().filter(|f| f.piece_of.is_none()).count().max(1);
    let bytes: u64 = x.funcs.iter().map(|f| f.end - f.start).sum::<u64>().max(1);
    let count = |l: Level| (0..x.facts.len()).filter(|&i| x.facts[whole(i)].level() == l).fold((0usize, 0u64), |c, i| (c.0 + x.facts[i].piece_of.is_none() as usize, c.1 + x.funcs[i].end - x.funcs[i].start));
    let imp = &e.imports().0;
    let mut o = format!("{}  {:.1} MB, {}, {} functions{}, {:.1} MB of code\n", path.rsplit('/').next().unwrap_or(path), e.data.len() as f64 / 1e6, e.describe(), total, match x.facts.len() - total.min(x.facts.len()) { 0 => String::new(), 1 => " (one of them in two pieces)".into(), n => format!(" and {n} split-off pieces") }, bytes as f64 / 1e6);
    for n in &e.notes { let _ = writeln!(o, "note: {n}"); }
    if e.guessed() { o.push_str("note: this file records no functions, so they were found by following calls; some starts and ends may be wrong\n") }
    o.push('\n');
    let mut row = |label: &str, c: (usize, u64), extra: String| { let _ = writeln!(o, "{label:<10} {:>6}  {:5.1}% of functions, {:5.1}% of code{}{extra}", c.0, 100.0 * c.0 as f64 / total as f64, 100.0 * c.1 as f64 / bytes as f64, if extra.is_empty() { "" } else { "  " }); };
    let mut src: BTreeMap<Src, usize> = BTreeMap::new();
    for f in x.facts.iter().filter(|f| f.piece_of.is_none()) { if let Some((_, s)) = &f.name { *src.entry(*s).or_default() += 1 } }
    row("named", count(Level::Named), src.iter().map(|(s, n)| format!("{n} {}", s.text())).collect::<Vec<_>>().join("; "));
    row("located", count(Level::Located), { let p = x.facts.iter().filter(|f| f.piece_of.is_none() && f.name.is_none() && f.source.is_none() && f.probably.is_some()).count(); if p > 0 { format!("source file known ({p} inferred from neighbours)") } else { "source file known".into() } });
    row("described", count(Level::Described), "has telling strings or library calls".into());
    let u = count(Level::Unknown);
    row("unknown", u, "nothing found yet".into());
    let mut out = String::new();
    for (what, hit) in can(e, &x) { let _ = writeln!(out, "  {what}: {}", hit.iter().map(|(c, n)| format!("{n} ({c} function{})", if *c == 1 { "" } else { "s" })).collect::<Vec<_>>().join(", ")); }
    let can = out;
    if !can.is_empty() { let _ = write!(o, "\nWhat it can do, from the library calls its code makes:\n{can}"); }
    let mut files: HashMap<&str, usize> = HashMap::default();
    for f in x.facts.iter().filter(|f| f.piece_of.is_none()) { if let Some(s) = &f.source { *files.entry(s.rsplit_once(':').map_or(s.as_str(), |a| a.0)).or_default() += 1 } }
    let mut files: Vec<_> = files.into_iter().collect();
    files.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    if !files.is_empty() {
        let _ = writeln!(o, "\nSource files named inside the binary ({}):", files.len());
        for (f, n) in files.iter().take(limit) { let _ = writeln!(o, "  {f} ({n} functions)"); }
    }
    let mut un: Vec<usize> = (0..x.facts.len()).filter(|&i| x.facts[i].name.is_none() && x.facts[i].piece_of.is_none()).collect();
    un.sort_by_key(|&i| std::cmp::Reverse((x.facts[i].callers, x.funcs[i].end - x.funcs[i].start)));
    if !un.is_empty() {
        let _ = writeln!(o, "\nMost useful to name next (most callers first):");
        for &i in un.iter().take(limit) { let _ = writeln!(o, "  {}", x.facts[i].line(x.funcs[i], imp)); }
    }
    (o, 100.0 * u.0 as f64 / total as f64)
}

/// Remember every symbol-backed name by fingerprint.
pub fn learn(e: &Elf) -> Result<(usize, usize), String> {
    let x = all(e);
    let v: Vec<(u128, String)> = x.funcs.iter().zip(x.facts).filter(|(f, _)| f.end - f.start >= MIN_BYTES).filter_map(|(_, x)| match x.name { Some((n, Src::Symbol)) => Some((x.print, demangle(&n))), _ => None }).collect();
    if v.is_empty() { return Err("no function symbols in this file, so there is nothing to learn from it".into()) }
    let n = v.len();
    Ok((n, Known::load().learn(v.into_iter())?))
}

/// Checks ERE's inferences against facts it already holds. Printed by `ere selftest`.
pub fn audit(e: &Elf) -> String {
    let x = all(e);
    let order: Vec<usize> = (0..x.facts.len()).filter(|&i| x.facts[i].piece_of.is_none()).collect();
    let (mut n, mut ok) = (0, 0);
    for (k, u) in neighbours(&x.facts, &order).into_iter().enumerate() { if let (Some(a), Some(b)) = (unit(&x.facts[order[k]]), u) { n += 1; ok += (a == b) as usize } }
    // A function with its own exported symbol is never a split-off piece.
    let mut sym = crate::fast::HashSet::default();
    e.symbols(|n, v, def| if def && !n.windows(5).any(|w| w == b".cold") { sym.insert(v); });
    let r: Vec<(u64, u64)> = x.funcs.iter().map(|f| (f.start, f.end)).collect();
    let ps = scan::parents(e, &r);
    let bad = ps.keys().filter(|a| sym.contains(a)).count();
    let (mut a, mut t) = ([0; 2], [0; 2]);
    let mut bad_names = String::new();
    for (i, n, s) in &x.inferred {
        let Some((real, Src::Symbol)) = &x.facts[*i].name else { continue };
        let c = if *s == Src::Assert { &mut a } else { &mut t };
        c[0] += 1;
        // A table says what a function is registered as; the symbol usually adds a prefix to it.
        let short = |s: &str| s.to_lowercase().replace(['_', '-', '.'], "");
        let last = n.rsplit("::").next().unwrap_or(n);
        let good = short(real).contains(&short(last));
        c[1] += good as i32;
        if !good && bad_names.lines().count() < 24 { let _ = writeln!(bad_names, "  {} {n:?} is really {}", s.text(), clip(real, 80)); }
    }
    // How many of the functions this file lists would be found if it listed none?
    let mut seeds = vec![];
    e.symbols(|_, v, d| if d && e.is_code(v) && e.syms_dynamic(v) { seeds.push(v) });
    let d = isa::discover(e, &seeds);
    let real: crate::fast::HashSet<u64> = x.funcs.iter().zip(&x.facts).filter(|(_, a)| a.piece_of.is_none()).map(|(f, _)| f.start).collect();
    let all: crate::fast::HashSet<u64> = e.funcs().iter().map(|f| f.start).collect();
    let hit = d.iter().filter(|f| real.contains(&f.start)).count();
    let wrong = d.iter().filter(|f| !all.contains(&f.start) && e.func_at(f.start).is_some()).count();
    bad_names + &format!("{{\"unlisted_functions_found\":{hit},\"of\":{},\"false_starts\":{wrong}}}\n", real.len()) + &format!("{{\"assert_names\":{},\"assert_right\":{},\"table_names\":{},\"table_names_inside_symbol\":{}}}\n", a[0], a[1], t[0], t[1]) + &format!("{{\"neighbour_checks\":{n},\"neighbour_right\":{ok},\"pieces\":{},\"pieces_with_own_symbol\":{bad},\"functions_with_symbol\":{}}}\n", ps.len(), x.funcs.iter().filter(|f| sym.contains(&f.start)).count())
}
