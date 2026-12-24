//! Decompiler, first half: from a function's machine code to named values and plain control flow.
//! Works on the common language, so it is the same for every processor.
use crate::{elf::{Arch, Elf, Func}, facts, ir::*, isa, lift, scan};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use crate::fast::{HashMap, HashSet};

/// Registers the decompiler makes up: the entry stack pointer, condition-code operands, stack slots;
/// from `VAL` on, single-assignment values.
pub const SP0: Reg = 256; const CODES: Reg = 240; const FA: Reg = 260; const FB: Reg = 270; const FC: Reg = 280; const FLAG: Reg = 300; const SLOT: Reg = 5_000_000; pub const VAL: Reg = 10_000_000;

#[derive(Clone, Debug, PartialEq)]
pub enum End { Go(usize), If(E, usize, usize), Switch(E, Vec<(u64, usize)>, usize), Ret(Option<E>), Stop, /** A jump to an address no table explains. */ Lost(E) }
#[derive(Clone, Debug, PartialEq)]
pub enum D { Let(Reg, E), St(E, E, u8), /** Result, what is called, arguments. */ Call(Option<Reg>, Tgt, Vec<E>), Raw(String) }
#[derive(Clone, Debug, PartialEq)]
pub enum Tgt { Name(String), At(u64), Ptr(E) }
#[derive(Clone, Debug)]
pub struct Blk { pub ip: u64, pub code: Vec<S>, pub d: Vec<D>, pub end: End, pub phi: Vec<(Reg, Vec<(usize, E)>)> }
/// What a function takes and gives: whole-number arguments, float arguments, whether it returns something.
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct Proto { pub ints: usize, pub floats: usize, pub ret: Ret, pub vararg: Option<usize>, /** 32-bit x86: arguments in registers, and bytes the callee takes off the stack. */ /** Registers that carry arguments although the system's rules do not say so: whole numbers, then floats. */ pub odd: u64, /** MIPS: which pairs of float registers carry two small floats rather than one double. */ pub lone: u16, /** Arguments that are never looked at. */ pub holes: u32, /** Nothing is known: assume it takes what is there. */ pub guess: bool, /** Where floats and whole numbers share one row of places: which of the first places are floats. */ pub mix: u8, /** ARM: which float arguments take four bytes. */ pub short: u32, pub regs: u8, /** 32-bit x86: a float result in xmm0 instead of on the float stack. */ pub sse: bool, pub pops: u32, /** Which parameters take eight bytes on a 32-bit machine's stack. */ pub eights: u32, /** Parameters used as addresses. */ pub ptrs: u32, /** A 64-bit result in two 32-bit registers. */ pub wide: bool }
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub enum Ret { None, #[default] Int, Int4, F4, F8 }
/// A piece of the frame that stays memory because its address is used.
#[derive(Clone, Debug)]
pub struct Buf { pub at: i64, pub len: i64 }
/// Computed jumps whose table was found: cases, and where to note the value they switch on.
type Tables = HashMap<u64, (Vec<(u64, u64)>, u64, usize, E)>;
pub struct Dec<'a> { pub e: &'a Elf, pub f: Func, pub b: Vec<Blk>, pub proto: Proto, pub bufs: Vec<Buf>, /** Value of each parameter, in order. */ pub params: Vec<(Reg, bool)>, pub next: Reg, pub lost: Vec<String>, abi: Abi, protos: HashMap<u64, Proto>, depth: usize, pub calls: Vec<(Tgt, Proto)>, pub vops: Vec<Vo>, ips: Vec<Vec<(u64, usize)>>, jumps: HashMap<usize, u64>, map: HashMap<u64, usize>, never: HashMap<u64, bool>, wide: bool, quick: u8, /** Is the float result register the last of the two to be set? */ after: bool, /** Where the last conditional piece ended, what follows it, and its condition. */ run: Option<(usize, usize, E)>, /** Is the last thing done to the float result register, on every way out, to set it? The size of what it is set to. */ zeroed: Option<u8>, odd: u64, lone: u16, mix: u8, mipsw: [u8; 2], /** Did this pass find out something about another function that changes this one? */ learned: bool, /** Stack places that hold two arguments of four bytes at the start. */ twins: Vec<Reg>, /** ARM: the float registers that hold arguments: which, what part of it (0 all, 1 low, 2 high half). */ vfpar: Vec<(Reg, u8, u8)>, /** How wide each float parameter is, where that is certain. */ pub fwide: HashMap<Reg, u8>, /** May a whole byte's range be taken for the size of a table? Only when nothing better turns up. */ bytes: bool, /** 64-bit arguments of a 32-bit machine that sit in one place on the stack. */ pub wides: HashSet<Reg> }
#[allow(dead_code)]
struct Abi { gp: &'static [Reg], fp: Vec<Reg>, ret: Reg, ret2: Option<Reg>, fret: Reg, sp: Reg, lr: Option<Reg>, clob: Vec<Reg>, stack: i64, win: bool }

/// 32-bit x86: the registers a function takes its first arguments in, by the number in `Proto::regs`.
pub fn x86_regs(n: u8) -> &'static [Reg] { match n { 1 => &[1], 2 => &[1, 2], 3 => &[0], 4 => &[0, 2], 5 => &[0, 2, 1], _ => &[] } }
/// The registers left for whole numbers when the marked places hold floats.
fn win_gp(mix: u8) -> &'static [Reg] { static T: std::sync::OnceLock<Vec<Vec<Reg>>> = std::sync::OnceLock::new(); &T.get_or_init(|| (0..16).map(|m| [1, 2, 8, 9].into_iter().enumerate().filter(|(i, _)| m >> i & 1 == 0).map(|x| x.1).collect()).collect())[mix as usize & 15] }
fn mips_gp(n: usize, w: [u8; 2]) -> &'static [Reg] { let one = |w: u8| if w == 4 { 1 } else { 2 }; let mut at = 0; for w in w.iter().take(n) { let k = one(*w); if k == 2 { at += at & 1 } at += k } &[4 as Reg, 5, 6, 7][at.min(4)..] }
fn abi(e: &Elf) -> Abi {
    let f = |v: std::ops::Range<Reg>| v.map(|n| FP + n).collect::<Vec<_>>();
    let all = |ints: &[Reg], fl: std::ops::Range<Reg>| ints.iter().copied().chain(fl.flat_map(|n| [FP + n, FP + HI + n])).collect::<Vec<_>>();
    match e.arch {
        Arch::X64 if e.format == "PE" => Abi { gp: &[1, 2, 8, 9], fp: f(0..4), ret: 0, ret2: None, fret: FP, sp: 4, lr: None, clob: all(&[0, 1, 2, 8, 9, 10, 11], 0..6), stack: 40, win: true },
        Arch::X64 => Abi { gp: &[7, 6, 2, 1, 8, 9], fp: f(0..8), ret: 0, ret2: Some(2), fret: FP, sp: 4, lr: None, clob: all(&[0, 1, 2, 6, 7, 8, 9, 10, 11], 0..16), stack: 8, win: false },
        Arch::X86 => Abi { gp: &[], fp: vec![], ret: 0, ret2: Some(2), fret: crate::x86::ST, sp: 4, lr: None, clob: all(&[0, 1, 2], 0..8).into_iter().chain(192..200).collect(), stack: 4, win: false },
        Arch::Arm64 => Abi { gp: &[0, 1, 2, 3, 4, 5, 6, 7], fp: f(0..8), ret: 0, ret2: None, fret: FP, sp: 31, lr: Some(30), clob: all(&[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 30], 0..8).into_iter().chain(f(16..32)).chain((0..32).map(|n| FP + HI + n)).collect(), stack: 0, win: false },
        Arch::Riscv64 | Arch::Riscv32 => Abi { gp: &[10, 11, 12, 13, 14, 15, 16, 17], fp: f(10..18), ret: 10, ret2: (e.arch == Arch::Riscv32).then_some(11), fret: FP + 10, sp: 2, lr: Some(1), clob: [&[1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31][..], &f(0..8), &f(10..18), &f(28..32)].concat(), stack: 0, win: false },
        Arch::Arm => Abi { gp: &[0, 1, 2, 3], fp: if e.hard_float() { f(0..4) } else { vec![] }, ret: 0, ret2: Some(1), fret: FP, sp: 13, lr: Some(14), clob: all(&[0, 1, 2, 3, 12, 14], 0..4), stack: 0, win: false },
        Arch::Mips => Abi { gp: &[4, 5, 6, 7], fp: if e.hard_float() { vec![FP + 12, FP + 14] } else { vec![] }, ret: 2, ret2: Some(3), fret: FP, sp: 29, lr: Some(31), clob: [&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 31, 64, 65][..], &f(0..20)].concat(), stack: 16, win: false },
        Arch::Ppc | Arch::Ppc64 => Abi { gp: &[3, 4, 5, 6, 7, 8, 9, 10], fp: f(1..9), ret: 3, ret2: (e.arch == Arch::Ppc).then_some(4), fret: FP + 1, sp: 1, lr: Some(crate::ppc::LR), clob: [&[0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, crate::ppc::LR, crate::ppc::CTR, 114][..], &f(0..14)].concat(), stack: if e.arch == Arch::Ppc { 8 } else { 96 }, win: false },
    }
}
/// Arguments of common library functions: p pointer, i whole number, d double, f float; `.` more follow.
/// First letter: what comes back (v nothing, w 32-bit number, i word-sized number, p, d, f; x never returns).
const LIBC: &str = "getdtablesize w __fdelt_chk ii mblen wpi clearerr vp ttyname pi strsignal pi sysconf ii alarm wi getppid w getgid w getegid w setuid wi setgid wi gethostname wpi getcwd ppi readlink ippi symlink wpp link wpp ftruncate wii truncate wpi fsync wi execv wpp execve wppp execvp wpp getpgrp w setsid w getopt wipp sbrk pi nice wi pause w malloc pi calloc pii realloc ppi free vp memcpy pppi memmove pppi memset ppii memcmp wppi bcmp wppi memchr ppii memrchr ppii mempcpy pppi memmem ppipi bzero vpi strlen ip strnlen ipi strcmp wpp strncmp wppi strcasecmp wpp strncasecmp wppi strcoll wpp strcpy ppp strncpy pppi stpcpy ppp strcat ppp strncat pppi strchr ppi strrchr ppi strchrnul ppi strstr ppp strcasestr ppp strspn ipp strcspn ipp strpbrk ppp strtok ppp strtok_r pppp strsep ppp strdup pp strndup ppi strerror pi strtol ippi strtoul ippi strtoll ippi strtoull ippi strtod dpp atoi wp atol ip atoll ip atof dp puts wp putchar wi putc wip fputc wip fputs wpp fgets ppip fgetc wp getc wp getchar w ungetc wip printf wp. fprintf wpp. sprintf wpp. snprintf wpip. dprintf wip. vprintf wpp vfprintf wppp vsnprintf wpipp vsprintf wppp __printf_chk wip. __fprintf_chk wpip. __sprintf_chk wpiip. __snprintf_chk wpiiip. __vsnprintf_chk wpiiipp __vfprintf_chk wpipp asprintf wpp. perror vp fopen ppp fopen64 ppp fdopen pip freopen pppp fclose wp fflush wp fread ipiip fwrite ipiip fseek wpii fseeko wpii ftell ip ftello ip rewind vp feof wp ferror wp clearerr vp fileno wp setvbuf wppii open wpi. open64 wpi. openat wipi. creat wpi close wi read iipi write iipi pread iipii pwrite iipii lseek iiii lseek64 iiii stat wpp lstat wpp fstat wip stat64 wpp lstat64 wpp fstat64 wip access wpi unlink wp remove wp rename wpp mkdir wpi rmdir wp chdir wp getcwd ppi readlink ippi symlink wpp link wpp chmod wpi fchmod wii chown wpii opendir pp readdir pp closedir wp isatty wi ioctl wii. fcntl wii. dup wi dup2 wii pipe wp select wipppp poll wpii mmap ppiiiii munmap wpi mprotect wpii madvise wpii sysconf ii getpagesize w fork w vfork w execv wpp execve wppp execvp wpp waitpid wipi wait wp kill wii raise wi signal pip sigaction wipp sigprocmask wipp sigemptyset wp sigaddset wpi getpid w getppid w getuid w geteuid w getgid w getegid w setuid wi setgid wi getenv pp setenv wppi unsetenv wp putenv wp system wp time ip gettimeofday wpp clock_gettime wip clock i localtime pp gmtime pp localtime_r ppp gmtime_r ppp mktime ip strftime ipipp ctime pp nanosleep wpp sleep wi usleep wi exit xi _exit xi abort x atexit wp __stack_chk_fail x __chk_fail x __assert_fail xppip __errno_location p __error p __ctype_b_loc p __ctype_tolower_loc p __ctype_toupper_loc p tolower wi toupper wi isalpha wi isdigit wi isalnum wi isspace wi isupper wi islower wi isprint wi ispunct wi isxdigit wi qsort vpiip bsearch pppiip abs wi labs ii rand w srand vi random i srandom vi drand48 d getrandom ipii socket wiii connect wipi bind wipi listen wii accept wipp send iipii recv iipii sendto iipiipi recvfrom iipiipp shutdown wii setsockopt wiiipi getsockopt wiiipp getaddrinfo wpppp freeaddrinfo vp gethostbyname pp htons wi ntohs wi htonl wi ntohl wi inet_pton wipp inet_ntop pippi dlopen ppi dlsym ppp dlclose wp dlerror p setlocale pip nl_langinfo pi setjmp wp _setjmp wp __sigsetjmp wpi longjmp xpi siglongjmp xpi pthread_create wpppp pthread_join wip pthread_mutex_init wpp pthread_mutex_lock wp pthread_mutex_unlock wp pthread_mutex_destroy wp pthread_self i pthread_once wpp pthread_cond_wait wpp pthread_cond_signal wp pthread_cond_broadcast wp sqrt dd sin dd cos dd tan dd asin dd acos dd atan dd atan2 ddd exp dd exp2 dd log dd log2 dd log10 dd log1p dd expm1 dd pow ddd fmod ddd floor dd ceil dd trunc dd round dd rint dd nearbyint dd fabs dd hypot ddd cbrt dd sinh dd cosh dd tanh dd fmin ddd fmax ddd copysign ddd ldexp ddi frexp ddp modf ddp sqrtf ff sinf ff cosf ff expf ff logf ff powf fff floorf ff ceilf ff fabsf ff fmodf fff _Znwm pi _Znam pi _ZdlPv vp _ZdlPvm vpi _ZdaPv vp __cxa_atexit wppp __cxa_throw xppp __cxa_begin_catch pp __cxa_end_catch v _ZSt9terminatev x err xip. errx xip. warn vp. warnx vp. error wiip. regcomp wppi regexec wppipi regfree vp getopt wipp getopt_long wipppp syslog vip. openlog vpii gettext pp dcgettext pppi bindtextdomain ppp textdomain pp fputs_unlocked wpp fwrite_unlocked ipiip putchar_unlocked wi getline ippp getdelim ippip sscanf wpp. __isoc99_sscanf wpp. __isoc23_sscanf wpp. fscanf wpp. scanf wp. __isoc23_strtol ippi __isoc23_strtoul ippi __isoc23_strtoll ippi __isoc23_strtoull ippi memccpy pppii __memcpy_chk pppii __memset_chk ppiii __memmove_chk pppii __strcpy_chk pppi __strcat_chk pppi __strncpy_chk pppii tcgetpgrp wi tcsetpgrp wii tcgetattr wip tcsetattr wiip vasprintf wppp __asprintf_chk wpip. __vasprintf_chk wpipp __realpath_chk pppi realpath ppp basename pp dirname pp mkstemp wp mkstemp64 wp mkdtemp pp tmpfile p fputws wpp towlower wi towupper wi mbstowcs ippi wcstombs ippi mbtowc wppi wctomb wpi wcslen ip iconv ippppp iconv_open ppp iconv_close wp setsid w setpgid wii getpgid wi killpg wii umask wi utimes wpp futimens wip utimensat wippi sync v fdatasync wi flock wii lockf wiii fnmatch wppi glob wpipp globfree vp getpwnam pp getpwuid pi getgrnam pp getgrgid pi getlogin p uname wp getrlimit wip getrlimit64 wip setrlimit wip setrlimit64 wip getrusage wip times ip epoll_create wi epoll_create1 wi epoll_ctl wiiip epoll_wait wipii eventfd wii inotify_init w readv iipi writev iipi sendmsg iipi recvmsg iipi socketpair wiiip getpeername wipp getsockname wipp inet_addr wp gai_strerror pi pthread_mutexattr_init wp pthread_mutexattr_settype wpi pthread_mutexattr_destroy wp pthread_mutex_trylock wp pthread_cond_init wpp pthread_cond_destroy wp pthread_detach wi pthread_key_create wpp pthread_getspecific pi pthread_setspecific wip pthread_rwlock_rdlock wp pthread_rwlock_wrlock wp pthread_rwlock_unlock wp sem_init wpii sem_wait wp sem_post wp sem_destroy wp sched_yield w posix_memalign wpii aligned_alloc pii malloc_usable_size ip strtof fpp difftime dii asctime pp gmtime_s wpp clock_getres wip timegm ip tzset v __longjmp_chk xpi popen ppp pclose wp arc4random w __ctype_get_mb_cur_max i";
pub fn libc_text(n: &str) -> Option<&'static str> {
    static T: std::sync::OnceLock<HashMap<&'static str, &'static str>> = std::sync::OnceLock::new();
    T.get_or_init(|| { let w: Vec<&str> = include_str!("shapes.txt").split(' ').chain(LIBC.split(' ')).collect(); w.chunks(2).map(|c| (c[0], c[1])).collect() }).get(n).copied()
}
pub fn libc(n: &str) -> Option<(Proto, bool)> {
    let s = libc_text(n)?;
    let (r, a) = s.split_at(1);
    let ints = a.matches(['i', 'p']).count(); let floats = a.matches(['d', 'f']).count();
    Some((Proto { odd: 0, lone: 0, holes: 0, guess: false, mix: a.chars().filter(|c| *c != '.').take(8).enumerate().fold(0, |n, (i, c)| n | (matches!(c, 'd' | 'f') as u8) << i), short: a.chars().filter(|c| matches!(c, 'd' | 'f')).enumerate().fold(0, |n, (i, c)| n | ((c == 'f') as u32) << i), regs: 0, sse: false, pops: 0, eights: 0, ptrs: 0, wide: false, ints, floats, ret: match r { "v" | "x" => Ret::None, "w" => Ret::Int4, "d" => Ret::F8, "f" => Ret::F4, _ => Ret::Int }, vararg: a.contains('.').then_some(ints) }, r == "x"))
}
/// What further arguments a printf or scanf format takes: `s` text, `p` another pointer, `i` four bytes, `w` a
/// machine word, `q` eight bytes, `d` a double, `D` a long double.
pub fn format_kinds(f: &str, scan: bool, pe: bool) -> Vec<char> {
    let mut v: Vec<(Option<usize>, char)> = vec![]; let mut c = f.chars().peekable();
    while let Some(x) = c.next() {
        if x != '%' { continue }
        let (mut long, mut word, mut wide, mut skip, mut n, mut at) = (0, false, false, false, 0usize, None);
        while let Some(x) = c.next() {
            let k = match x {
                '%' => break, '$' => { at = Some(n); n = 0; continue } '0'..='9' => { n = n.saturating_mul(10).saturating_add(x as usize - 48); if pe && n == 64 && word { long = 2 } continue }
                '*' => { if scan { skip = true } else { v.push((None, 'i')) } continue }
                'l' => { long += 1; continue } 'q' | 'j' => { long = 2; continue } 'z' | 't' | 'I' => { word = true; continue } 'L' => { wide = true; continue } 'h' | '-' | '+' | ' ' | '#' | '.' | '\'' => continue,
                'm' if scan => continue, 'm' => break,
                '[' if scan => { let mut first = true; while let Some(x) = c.next() { if x == '^' && first { continue } if x == ']' && !first { break } first = false } 'p' }
                _ if scan => 'p', 'e' | 'f' | 'g' | 'a' | 'E' | 'F' | 'G' | 'A' => if wide { 'D' } else { 'd' }, 's' | 'S' => 's', 'p' | 'n' => 'p',
                'd' | 'i' | 'u' | 'x' | 'X' | 'o' | 'c' | 'C' => if long > 1 { 'q' } else if word || long == 1 && !pe { 'w' } else { 'i' },
                _ => break,
            };
            if !skip { v.push((at, k)) } break
        }
    }
    if v.iter().any(|x| x.0.is_some()) { v.sort_by_key(|x| x.0); v.dedup_by_key(|x| x.0) }
    v.into_iter().map(|x| x.1).collect()
}
/// Which arguments of a C library function are text that ends in a zero, and which one is a printf format.
pub fn text_args(n: &str) -> (&'static [usize], Option<usize>) {
    match n.trim_end_matches("64") {
        "printf" | "scanf" => (&[0], Some(0)), "sscanf" | "fscanf" | "__isoc99_sscanf" | "__isoc23_sscanf" => (&[1], Some(1)), "error" => (&[2], Some(2)), "fprintf" | "dprintf" | "asprintf" | "sprintf" | "syslog" | "__isoc99_fscanf" | "__isoc23_fscanf" => (&[1], Some(1)), "snprintf" => (&[2], Some(2)), "err" | "errx" => (&[1], Some(1)), "warn" | "warnx" => (&[0], Some(0)),
        "vprintf" | "puts" | "fputs" | "perror" | "strlen" | "strdup" | "atoi" | "atol" | "atof" | "strtol" | "strtoul" | "strtoll" | "strtoull" | "strtod" | "strtof" | "getenv" | "secure_getenv" | "unsetenv" | "system" | "open" | "creat" | "access" | "unlink" | "rmdir" | "mkdir" | "chdir" | "opendir" | "remove" | "stat" | "lstat" | "dlopen" | "chmod" | "chown" | "sysopen" | "readlink" | "realpath" | "mkfifo" | "scandir" | "getpwnam" | "getgrnam" | "gethostbyname" | "strchr" | "strrchr" => (&[0], None),
        "vfprintf" | "vsprintf" | "strcpy" | "strcat" | "strncat" | "strncpy" | "stpcpy" | "strtok" | "strtok_r" | "strsep" | "fdopen" | "setlocale" | "dlsym" | "openat" | "unlinkat" | "faccessat" => (&[1], None), "vsnprintf" | "strftime" => (&[2], None),
        "strcmp" | "strcasecmp" | "strncmp" | "strncasecmp" | "strcoll" | "strstr" | "strcasestr" | "strspn" | "strcspn" | "strpbrk" | "fopen" | "freopen" | "popen" | "rename" | "link" | "symlink" | "setenv" | "execl" | "execlp" | "getaddrinfo" | "bindtextdomain" => (&[0, 1], None),
        "gettext" | "textdomain" => (&[0], None), "dgettext" | "dcgettext" => (&[0, 1], None),
        _ => (&[], None),
    }
}


/// The same value, though perhaps masked at another width.
fn alike(a: &E, b: &E) -> bool { fn bare(e: &E) -> &E { match e { E::Un(U::Zx, _, a) => bare(a), e => e } } if a == b { return true } if let (E::Un(U::Zx, ..), _) | (_, E::Un(U::Zx, ..)) = (a, b) && !matches!(b, E::Un(U::Zx, ..)) { return false } match (bare(a), bare(b)) { (E::Bi(B::And, _, a, b), E::Bi(B::And, _, c, d)) => b == d && matches!(**b, E::K(_)) && bare(a) == bare(c), (E::Bi(B::Add, w, a, b), E::Bi(B::Add, z, c, d)) => bare(a) == bare(c) && matches!((&**b, &**d), (E::K(x), E::K(y)) if x & mask(*w.min(z)) == y & mask(*w.min(z))), _ => false } }
pub fn swap(e: &mut E, f: &mut dyn FnMut(&E) -> Option<E>) { if let Some(n) = f(e) { *e = n; return } e.parts_mut(&mut |p| swap(p, f)) }
/// Replace part of an expression wherever it appears.
pub fn subst(e: &E, f: &mut dyn FnMut(&E) -> Option<E>) -> E { let mut e = e.clone(); swap(&mut e, f); e }
fn each_e(s: &mut S, f: &mut dyn FnMut(&mut E)) {
    match s { S::Set(_, e) => f(e), S::St(a, v, _) => { f(a); f(v) } S::Fl(_, x) => { f(&mut x.a); f(&mut x.b); f(&mut x.c) } S::Call(To::Reg(e)) | S::Jmp(To::Reg(e)) | S::Br(e, _) => f(e), S::If(e, v) => { f(e); for s in v { each_e(s, f) } } _ => {} }
}
fn end_e(e: &mut End, f: &mut dyn FnMut(&mut E)) { match e { End::If(c, ..) => f(c), End::Switch(c, ..) | End::Lost(c) => f(c), End::Ret(Some(c)) => f(c), _ => {} } }
/// Does running these leave the condition they ran under as it was?
fn steady(c: &E, v: &[S]) -> bool { v.iter().all(|s| match s { S::Set(q, _) => !c.has(&|p| *p == E::R(*q)), S::St(..) => !c.has(&|p| matches!(p, E::Ld(..))), _ => false }) }
fn undef() -> E { E::Name("undef".into(), vec![]) }
pub fn is_undef(e: &E) -> bool { matches!(e, E::Name(n, _) if n == "undef") }

#[derive(Default, Clone, Copy)]
struct Use { all: bool, lo: bool, hi: bool, float: bool }
impl<'a> Dec<'a> {
    fn blank(e: &'a Elf, f: Func, depth: usize) -> Dec<'a> { Dec { e, f, b: vec![], proto: Proto::default(), bufs: vec![], params: vec![], next: VAL, lost: vec![], abi: abi(e), protos: HashMap::default(), depth, calls: vec![], vops: vec![], ips: vec![], jumps: HashMap::default(), map: HashMap::default(), never: HashMap::default(), wide: false, quick: 0, after: false, run: None, zeroed: None, odd: 0, lone: 0, mix: 0, mipsw: [8, 8], learned: false, twins: vec![], vfpar: vec![], fwide: HashMap::default(), bytes: false, wides: HashSet::default() } }
    pub fn new(e: &'a Elf, f: Func) -> Result<Dec<'a>, String> { let d = Self::deep(e, f, 0)?; e.seen.lock().unwrap().insert(f.start, (d.proto, 0)); Ok(d) }
    fn deep(e: &'a Elf, f: Func, depth: usize) -> Result<Dec<'a>, String> {
        let d = Self::once_over(e, f, depth, None)?;
        // A function that calls itself is read again once it is known what it takes.
        if !d.calls.iter().any(|c| matches!(c.0, Tgt::At(a) if a & !((e.arch == Arch::Arm) as u64) == f.start)) { return Ok(d) }
        let p = d.proto; Self::once_over(e, f, depth, Some(p))
    }
    /// 32-bit machines give eight-byte results in two registers. That a function does shows in what its callers go on to read.
    fn once_over(e: &'a Elf, f: Func, depth: usize, own: Option<Proto>) -> Result<Dec<'a>, String> {
        let mut d = Self::pass(e, f, depth, own)?;
        for _ in 0..3 { if !d.learned { break } d = Self::pass(e, f, depth, own)? }
        Ok(d)
    }
    fn pass(e: &'a Elf, f: Func, depth: usize, own: Option<Proto>) -> Result<Dec<'a>, String> {
        let mut d = Self::blank(e, f, depth); if let Some(p) = own { d.protos.insert(f.start, p); }
        d.graph()?;
        d.guard();
        d.finish_calls();
        d.pair();
        d.frame();
        d.quick();
        d.vfp();
        d.zeroed = d.set_last();
        d.after = d.float_after();
        d.row();
        d.strays();
        d.flags();
        d.vectors();
        d.ssa()?;
        if d.ptr() == 4 { fn bare(e: &mut E) { e.parts_mut(&mut |p| bare(p)); if let E::Ld(a, _) = e { while let E::Un(U::Zx, 4 | 8, x) = &**a { *a = x.clone() } } } for b in &mut d.b { for x in &mut b.d { if let D::St(a, ..) = x { while let E::Un(U::Zx, 4 | 8, y) = a { *a = (**y).clone() } } each_d(x, &mut bare) } } }
        crate::tidy::run(&mut d);
        d.settle();
        Ok(d)
    }
    /// How a function runs: its straight pieces and where each goes next, jump tables included.
    pub fn flow(e: &'a Elf, f: Func) -> Result<Vec<(u64, Vec<u64>)>, String> { let mut d = Self::blank(e, f, 0); d.graph()?; Ok((0..d.b.len()).map(|k| (d.b[k].ip, d.succ(k).into_iter().map(|j| d.b[j].ip).collect())).collect()) }
    /// For tests: every value used must be defined somewhere.
    pub fn verify(&self, at: &str) {
        if std::env::var_os("SQETCH_VERIFY").is_none() { return }
        let mut def: HashSet<Reg> = self.params.iter().map(|p| p.0).collect(); def.insert(SP0); let mut used = HashSet::default();
        for b in &self.b { for (v, a) in &b.phi { def.insert(*v); for x in a { regs(&x.1, &mut used) } } for d in &b.d { if let D::Let(v, _) | D::Call(Some(v), ..) = d { def.insert(*v); } let mut d = d.clone(); each_d(&mut d, &mut |e| regs(e, &mut used)) } let mut e = b.end.clone(); end_e(&mut e, &mut |e| regs(e, &mut used)) }
        for u in used { if !def.contains(&u) { eprintln!("{at}: value {u} is never defined"); self.dump(); return } }
    }
    fn dump(&self) { for (i, b) in self.b.iter().enumerate() { eprintln!("b{i} phi {:?}\n   {:?}\n   {:?}", b.phi, b.d, b.end) } eprintln!("----") }
    /// Do floats and whole numbers share one row of places here?
    pub fn abi_row(&self) -> bool { self.abi.win || self.e.arch == Arch::Mips }
    pub fn ptr(&self) -> u8 { self.e.arch.ptr() as u8 }

    // Control flow -----------------------------------------------------------------------------------
    /// Is this address part of the function? A compiler may move rarely-run parts of it elsewhere.
    fn inside(&self, t: u64) -> bool {
        let t = if self.e.arch == Arch::Arm { t & !1 } else { t };
        if t >= self.f.start && t < self.f.end { return true }
        match self.e.func_at(t) { None => false, Some(g) if g.start != t => true, Some(g) => { let had = self.e.piece.lock().unwrap().get(&t).copied(); let p = had.unwrap_or_else(|| { let p = scan::parents(self.e, &[(g.start, g.end)]).get(&g.start).copied(); self.e.piece.lock().unwrap().insert(t, p); p }); p == Some(self.f.start) } }
    }
    pub fn stub_name(&self, t: u64) -> Option<String> { let t = if self.e.arch == Arch::Arm { t & !1 } else { t }; let (names, at) = self.e.imports(); at.get(&t).map(|k| names[*k as usize].clone()) }
    /// The function behind a stub, when this file has it itself.
    fn real(&self, t: u64) -> u64 { self.stub_name(t).filter(|n| libc_text(n).is_none()).and_then(|n| self.e.own(&n)).filter(|v| self.e.is_code(v & !((self.e.arch == Arch::Arm) as u64)) && self.stub_name(*v).is_none()).unwrap_or(t) }
    /// Does calling this address never come back?
    fn final_call(&mut self, t: u64) -> bool {
        if let Some(n) = self.stub_name(t) { return libc(&n).is_some_and(|p| p.1) }
        if let Some(v) = self.never.get(&t) { return *v }
        if self.e.under(t & !((self.e.arch == Arch::Arm) as u64)).is_some_and(|n| n.ends_with("chk_fail")) { self.never.insert(t, true); return true }
        let g = self.e.func_at(t & !((self.e.arch == Arch::Arm) as u64));
        let v = g.is_some_and(|g| g.end - g.start < 4096 && { let mut out = false; isa::each(self.e, g, |i| match i.flow { isa::Flow::Ret | isa::Flow::IndJump => out = true, isa::Flow::Jump | isa::Flow::Branch => if !(i.refs()[0].0 >= g.start && i.refs()[0].0 < g.end) { out = true }, _ => {} }); !out });
        self.never.insert(t, v);
        v
    }
    fn ends(&mut self, v: &[S]) -> bool { v.iter().any(|s| match s { S::Call(To::At(t)) => self.final_call(*t), S::No(t) => t.starts_with("trap") || matches!(t.as_str(), "ud2" | "int3" | "hlt"), _ => false }) }
    fn graph(&mut self) -> Result<(), String> {
        let mut tables: Tables = HashMap::default();
        let start = self.f.entry();
        for _ in 0..40 {
            // Read every instruction that can be reached.
            let mut steps: BTreeMap<u64, lift::Step> = BTreeMap::new();
            let mut leads: BTreeSet<u64> = BTreeSet::from([start]);
            let mut todo = vec![start];
            fn targets(v: &[S], f: &mut dyn FnMut(u64)) { for s in v { match s { S::Br(_, t) | S::Jmp(To::At(t)) => f(*t), S::If(_, v) => targets(v, f), _ => {} } } }
            while let Some(a) = todo.pop() {
                let mut ip = a;
                while !steps.contains_key(&ip) {
                    let Some(s) = lift::read(self.e, ip, true) else { break };
                    let next = s.next;
                    if self.e.arch == Arch::X86 && matches!(s.code.last(), Some(S::Ret)) && let Some(o) = self.e.off(ip) && self.e.data.get(o) == Some(&0xc2) { self.proto.pops = u16::from_le_bytes([self.e.data[o + 1], self.e.data[o + 2]]) as u32 }
                    let stops = matches!(s.code.last(), Some(S::Jmp(_) | S::Ret)) || self.ends(&s.code) && !matches!(s.code.last(), Some(S::If(..)));
                    let mut ts = vec![];
                    targets(&s.code, &mut |t| ts.push(t));
                    for t in ts { if self.inside(t) { leads.insert(t); if !steps.contains_key(&t) { todo.push(t) } } }
                    if let Some((v, ..)) = tables.get(&ip) { for (_, t) in v { leads.insert(*t); if !steps.contains_key(t) { todo.push(*t) } } }
                    if s.end || s.fork { leads.insert(next); }
                    steps.insert(ip, s);
                    if steps.len() > 40_000 { return Err("this function is too large to decompile".into()) }
                    if stops { break }
                    ip = next;
                }
            }
            self.build(&steps, &leads, &tables);
            self.plain_places();
            let mut found = false;
            for k in 0..self.b.len() {
                let End::Lost(t) = &self.b[k].end else { continue };
                let at = self.jumps[&k];
                if tables.contains_key(&at) { continue }
                if let Some(v) = self.table(k, t.clone()) { found = true; tables.insert(at, v); }
            }
            if !found { break }
        }
        Ok(())
    }
    /// Addresses worked out in a scratch register are written in full, so that two uses of one place look alike.
    fn plain_places(&mut self) {
        for b in &mut self.b {
            let mut now: Vec<(Reg, E)> = vec![];
            for s in &mut b.code {
                if !now.is_empty() { each_e(s, &mut |e| swap(e, &mut |p| if let E::R(q) = p { now.iter().find(|x| x.0 == *q).map(|x| x.1.clone()) } else { None })) }
                if let S::Set(q, e) = s { let q = *q; now.retain(|x| x.0 != q && !x.1.has(&|p| *p == E::R(q))); if (TMP..TMP + 15).contains(&q) && matches!(e, E::Bi(B::Add, _, a, b) if matches!((&**a, &**b), (E::R(g), E::K(_)) if *g != q)) { now.push((q, e.clone())) } }
                if matches!(s, S::Call(_) | S::No(_)) { now.clear() }
            }
        }
    }
    fn fresh(&mut self, ip: u64) -> usize { self.b.push(Blk { ip, code: vec![], d: vec![], end: End::Stop, phi: vec![] }); self.ips.push(vec![]); self.b.len() - 1 }
    fn goal(&mut self, t: u64) -> usize {
        if let Some(k) = self.map.get(&t) { return *k }
        // Outside: a call in tail position.
        let k = self.fresh(t);
        if !self.inside(t) { self.b[k].code.push(S::Call(To::At(t))); self.ips[k].push((t, 0)); self.b[k].end = if self.final_call(t) { End::Stop } else { End::Ret(None) } }
        self.map.insert(t, k);
        k
    }
    /// Like `goal`, but every jump out of the function is a call of its own, with its own arguments.
    fn lone(&mut self, t: u64) -> usize { let k = self.goal(t); if !self.inside(t) { self.map.remove(&t); } k }
    fn build(&mut self, steps: &BTreeMap<u64, lift::Step>, leads: &BTreeSet<u64>, tables: &Tables) {
        // Compilers for x86-64 use the old floating point unit for one thing only: numbers of 80 bits.
        if self.e.arch == Arch::X64 && steps.keys().any(|ip| self.e.slice(*ip, ip + 2).is_some_and(|b| b[0] & 0xf8 == 0xd8 || b[0] & 0xf0 == 0x40 && b[1] & 0xf8 == 0xd8)) { let t = "arithmetic on 80-bit numbers (long double), written as double, which is less exact"; if !self.lost.iter().any(|l| l == t) { self.lost.push(t.into()) } }
        self.b.clear(); self.ips.clear(); self.jumps.clear(); self.map.clear();
        let heads: Vec<u64> = std::iter::once(self.f.entry()).chain(leads.iter().copied().filter(|a| *a != self.f.entry())).filter(|a| steps.contains_key(a)).collect();
        for a in &heads { let k = self.fresh(*a); self.map.insert(*a, k); }
        for a in heads {
            let mut cur = self.map[&a]; let mut ip = a;
            loop {
                let Some(s) = steps.get(&ip) else { self.b[cur].end = End::Stop; break };
                let mut n = 0;
                match self.lay(&s.code, cur, ip, s.next, &mut n, tables) { None => break, Some(c) => cur = c }
                ip = s.next;
                if self.map.contains_key(&ip) && leads.contains(&ip) { let g = self.map[&ip]; self.b[cur].end = End::Go(g); break }
            }
        }
    }
    fn lay(&mut self, v: &[S], mut cur: usize, ip: u64, next: u64, n: &mut usize, tables: &Tables) -> Option<usize> {
        for (i, s) in v.iter().enumerate() {
            for (j, (_, at, sub, e)) in tables { if *at == ip && *sub == *n { self.b[cur].code.push(S::Set(note(*j), e.clone())); self.ips[cur].push((ip, usize::MAX)) } }
            *n += 1;
            match s {
                S::Br(c, t) => { let yes = self.lone(*t); let no = if i + 1 == v.len() { self.goal(next) } else { self.fresh(ip) }; self.b[cur].end = End::If(c.clone(), yes, no); if i + 1 == v.len() { return None } cur = no }
                S::Jmp(To::At(t)) => { let k = self.lone(*t); self.b[cur].end = End::Go(k); return None }
                S::Jmp(To::Reg(e)) => { self.jumps.insert(cur, ip); self.b[cur].end = match tables.get(&ip) { Some((c, ..)) if c.is_empty() => End::Stop, Some((c, ..)) => { let c = c.iter().map(|(v, t)| (*v, self.goal(*t))).collect(); End::Switch(r(note(ip)), c, usize::MAX) } None => End::Lost(e.clone()) }; return None }
                S::Ret => { self.b[cur].end = End::Ret(None); return None }
                S::If(c, w) => {
                    // Instructions in a row that run under one condition are one block.
                    if let Some((x, no, was)) = self.run.take() && no == cur && was == *c && self.b[cur].code.is_empty() { if let Some(x) = self.lay(w, x, ip, next, n, tables) { self.b[x].end = End::Go(no); self.run = steady(c, w).then(|| (x, no, c.clone())) } continue }
                    let (yes, no) = (self.fresh(ip), self.fresh(ip)); self.b[cur].end = End::If(c.clone(), yes, no); if let Some(x) = self.lay(w, yes, ip, next, n, tables) { self.b[x].end = End::Go(no); self.run = steady(c, w).then(|| (x, no, c.clone())) } cur = no
                }
                s => {
                    if let S::No(t) = s && (t.starts_with("trap") || matches!(t.as_str(), "ud2" | "int3" | "hlt")) { self.b[cur].end = End::Stop; return None }
                    self.b[cur].code.push(s.clone()); self.ips[cur].push((ip, *n - 1));
                    if self.ends(std::slice::from_ref(s)) { self.b[cur].end = End::Stop; return None }
                }
            }
        }
        Some(cur)
    }
    pub fn succ(&self, k: usize) -> Vec<usize> { match &self.b[k].end { End::Go(a) => vec![*a], End::If(_, a, b) => if a == b { vec![*a] } else { vec![*a, *b] }, End::Switch(_, v, d) => { let mut o: Vec<usize> = v.iter().map(|x| x.1).collect(); if *d != usize::MAX { o.push(*d) } o.sort_unstable(); o.dedup(); o } _ => vec![] } }
    pub fn preds(&self) -> Vec<Vec<usize>> { let mut p = vec![vec![]; self.b.len()]; for k in 0..self.b.len() { for s in self.succ(k) { p[s].push(k) } } p }
    /// Read memory the program never changes, or its first value.
    pub fn read(&self, a: u64, n: u8) -> Option<u64> {
        if n == self.ptr() && let Ok(i) = self.e.fixups().binary_search_by_key(&a, |x| x.0) { return match &self.e.fixups()[i].1 { crate::elf::Fix::Ptr(p) => Some(*p), _ => None } }
        let o = self.e.off(a)?; let b = self.e.data.get(o..o + n as usize)?;
        let mut v = [0u8; 8]; v[..n as usize].copy_from_slice(b); if self.e.be { v[..n as usize].reverse() }
        Some(u64::from_le_bytes(v))
    }
    fn fixed(&self, e: &E) -> Option<u64> { let mut x = e.clone(); for _ in 0..8 { let mut y = false; swap(&mut x, &mut |p| match p { E::Ld(a, n) => { if let E::K(a) = crate::tidy::simp(a) { y = true; return self.read(a, *n).map(E::K) } None } _ => None }); x = crate::tidy::simp(&x); if !y { break } } x.known() }
    /// Follow a computed jump back to the comparison that limits it, then read its table.
    fn table(&mut self, k: usize, t: E) -> Option<(Vec<(u64, u64)>, u64, usize, E)> { self.bytes = false; let r = self.table_at(k, t.clone()); if r.is_some() { return r } self.bytes = true; self.table_at(k, t) }
    fn table_at(&mut self, k: usize, t: E) -> Option<(Vec<(u64, u64)>, u64, usize, E)> {
        let preds = self.preds();
        let mut v: Vec<(E, bool)> = vec![(t, true)];
        let mut pins: HashMap<(usize, usize, String), Option<u64>> = HashMap::default();
        // `x & 7` alone says there are eight cases. A check further up may say that only six of them can happen.
        let mut first: Option<(Vec<(u64, u64)>, u64, usize, E)> = None; let mut left = 9;
        let mut at = k;
        for hop in 0..8 {
            if first.is_some() { left = left.min(3) - 1; if left == 0 { return first } }
            let code = self.b[at].code.clone();
            for j in (0..=code.len()).rev() {
                if j < code.len() { if back(&mut v, &code[j]).is_none() { return first } }
                if v[0].0.size() > 400 { return first }
                if j < code.len() && self.ips[at][j].1 == usize::MAX { continue }
                let simple: Vec<(E, bool)> = v.iter().map(|x| (crate::tidy::simp(&x.0), x.1)).collect();
                // Behind a check that always goes the other way, the jump is never made.
                if simple[1..].iter().any(|(c, yes)| c.known().is_some_and(|v| (v != 0) != *yes)) { return Some((vec![], 0, usize::MAX, E::K(0))) }
                let mut hit = self.solve(&simple);
                if hit.is_none() && simple[0].0.has(&|e| matches!(e, E::Ld(..))) {
                    // The table's address may sit in a register, or on the stack, since long before.
                    let mut any = false;
                    let held: Vec<(E, bool)> = simple.iter().map(|(e, y)| (crate::tidy::simp(&subst(e, &mut |p| { let c = match p { E::R(_) => true, E::Ld(a, w) if *w == self.ptr() => matches!(&**a, E::R(_)) || matches!(&**a, E::Bi(B::Add, _, b, c) if matches!((&**b, &**c), (E::R(_), E::K(_)))), _ => false }; if !c { return None } let v = pins.entry((at, j, format!("{p:?}"))).or_insert_with(|| self.held(&preds, at, j, p)).map(E::K); any |= v.is_some(); v })), *y)).collect();
                    if any { hit = self.solve(&held) }
                    // The index and its check were worked out before the loop, in registers of their own.
                    if hit.is_none() && simple.len() > 1 && (j == 0 || j == code.len()) {
                        let mut names: Vec<(usize, usize, Reg)> = vec![];
                        let w: Vec<(E, bool)> = simple.iter().map(|(e, y)| (crate::tidy::simp(&self.grow(&preds, at, j, e, 0, &mut names)), *y)).collect();
                        if let Some((x, cases)) = self.solve(&w) {
                            // Say which register holds the index where the jump is made.
                            let mut leaf = HashSet::default(); regs(&simple[0].0, &mut leaf); let mut leaf: Vec<E> = leaf.into_iter().map(E::R).collect();
                            { fn loads(e: &E, o: &mut Vec<E>) { if matches!(e, E::Ld(..)) { o.push(e.clone()) } e.parts(&mut |p| loads(p, o)) } loads(&simple[0].0, &mut leaf); }
                            for q in leaf { let v = crate::tidy::simp(&self.grow(&preds, at, j, &q, 0, &mut names)); if alike(&v, &x) || crate::tidy::simp(&un(U::Zx, 4, v.clone())) == crate::tidy::simp(&un(U::Zx, 4, x.clone())) { hit = Some((q, cases)); break }
                                // Only the finished address of the table entry is kept: the case follows from it.
                                let steps: Vec<(u64, u64)> = cases.iter().filter_map(|(i, t)| crate::tidy::simp(&subst(&v, &mut |p| alike(p, &x).then(|| E::K(*i)))).known().map(|k| (k, *t))).collect();
                                if steps.len() == cases.len() && steps.len() > 1 && steps[0].0 != steps[1].0 { hit = Some((q, steps)); break } }
                        }
                    }
                }
                if let Some((x, cases)) = hit {
                    let (ip, sub) = if j < code.len() { self.ips[at][j] } else { let ip = self.jumps.get(&at).copied().unwrap_or(0); (ip, 0) };
                    if ip == 0 { continue }
                    if first.as_ref().is_some_and(|f| cases.len() >= f.0.len()) { continue }
                    if v.len() == 1 && first.is_none() && cases.len() > 2 { first = Some((cases, ip, sub, x)); continue }
                    return Some((cases, ip, sub, x));
                }
            }
            if at == 0 { for x in &mut v { x.0 = self.begin(&x.0) } let simple: Vec<(E, bool)> = v.iter().map(|x| (crate::tidy::simp(&x.0), x.1)).collect(); if let Some((x, cases)) = self.solve(&simple) && let Some(&(ip, sub)) = self.ips[0].first() && first.as_ref().is_none_or(|f| cases.len() < f.0.len()) { return Some((cases, ip, sub, x)) } }
            let [p] = preds[at][..] else { return first };
            if let End::If(c, a, b) = &self.b[p].end { if a != b { v.push((c.clone(), *a == at)) } }
            if hop == 7 || p == at { return first }
            at = p;
        }
        first
    }
    /// The one constant a register or stack slot can hold just before statement `j` of block `at`, whichever way control got there.
    fn held(&self, preds: &[Vec<usize>], at: usize, j: usize, p: &E) -> Option<u64> {
        let mut o: Option<u64> = None;
        let mut seen: HashSet<usize> = HashSet::default();
        let mut todo = vec![(at, j)];
        while let Some((b, n)) = todo.pop() {
            let code = &self.b[b].code[..n];
            if let Some(j) = code.iter().rposition(|s| match (s, p) { (S::Set(q, _), E::R(g)) => q == g, (S::Call(_), E::R(g)) => self.abi.clob.contains(g), (S::St(a, _, w), E::Ld(b, n)) => w == n && *a == **b, _ => false }) {
                let e = match &code[j] { S::Set(_, e) | S::St(_, e, _) => e.clone(), _ => return None };
                let v = e.known().or_else(|| self.origin(b, j, e).and_then(|e| e.known()))?;
                if o.is_some_and(|o| o != v) { return None } o = Some(v);
            } else {
                if preds[b].is_empty() { return None }
                for &q in &preds[b] { if seen.insert(q) { todo.push((q, self.b[q].code.len())) } }
            }
        }
        o
    }
    /// An expression with every register replaced by how its value was made, as long as there is only
    /// one place that made it; what is left is named after the places it may come from.
    fn grow(&self, preds: &[Vec<usize>], at: usize, j: usize, e: &E, deep: u8, names: &mut Vec<(usize, usize, Reg)>) -> E {
        subst(e, &mut |p| {
            // A stack slot written in one place only.
            if let E::Ld(a, w) = p && deep < 7 && let Some(base) = match &**a { E::R(g) => Some(*g), E::Bi(B::Add, _, x, y) if let (E::R(g), E::K(_)) = (&**x, &**y) => Some(*g), _ => None } && base < 96 {
                let mut o: BTreeSet<(usize, usize)> = BTreeSet::new(); let mut seen: HashSet<usize> = HashSet::default(); let mut todo = vec![(at, j)];
                while let Some((b, n)) = todo.pop() {
                    if let Some(j) = self.b[b].code[..n].iter().rposition(|s| match s { S::St(b, _, m) => *b == **a && w <= m, S::Set(g, _) => *g == base, _ => false }) { if matches!(self.b[b].code[j], S::Set(..)) { return None } o.insert((b, j)); }
                    else { if preds[b].is_empty() { return None } for &p in &preds[b] { if seen.insert(p) { todo.push((p, self.b[p].code.len())) } } }
                }
                if o.len() == 1 && let Some(&(b, j)) = o.first() && let S::St(_, v, _) = &self.b[b].code[j] { return Some(un(U::Zx, *w, self.grow(preds, b, j, v, deep + 1, names))) }
                return None;
            }
            let E::R(q) = p else { return None }; if *q >= SLOT as Reg || deep > 7 { return None }
            let mut o: BTreeSet<(usize, usize)> = BTreeSet::new(); let mut seen: HashSet<usize> = HashSet::default(); let mut todo = vec![(at, j)];
            while let Some((b, n)) = todo.pop() {
                if let Some(j) = self.b[b].code[..n].iter().rposition(|s| matches!(s, S::Set(g, _) if g == q) || matches!(s, S::Call(_)) && self.abi.clob.contains(q)) { o.insert((b, j)); }
                else { if preds[b].is_empty() { if let Some(v) = self.given().iter().find(|x| x.0 == *q) { return Some(E::K(v.1)) } o.insert((usize::MAX, 0)); } for &p in &preds[b] { if seen.insert(p) { todo.push((p, self.b[p].code.len())) } } }
            }
            let &(b, j) = o.first()?;
            if o.len() == 1 && b != usize::MAX && let S::Set(_, e) = &self.b[b].code[j] && !e.has(&|x| matches!(x, E::Ld(..) | E::Cc(..) | E::Name(..))) && e.size() < 30 { return Some(self.grow(preds, b, j, e, deep + 1, names)) }
            // An address kept in the table the loader fills, or put aside on the stack.
            if o.len() == 1 && b != usize::MAX && let S::Set(_, l @ E::Ld(a, w)) = &self.b[b].code[j] && *w == self.ptr() { let g = crate::tidy::simp(&self.begin(&self.grow(preds, b, j, a, deep + 1, names))); if let Some(v) = g.known().and_then(|a| self.read(a, *w)).or_else(|| self.held(preds, b, j, l)) { return Some(E::K(v)) } }
            let key = (b, j, *q); let i = names.iter().position(|x| *x == key).unwrap_or_else(|| { names.push(key); names.len() - 1 }); Some(E::R(SLOT as Reg + 500_000 + i as Reg))
        })
    }
    fn solve(&self, v: &[(E, bool)]) -> Option<(E, Vec<(u64, u64)>)> {
        let t = &v[0].0;
        let direct = !t.has(&|e| matches!(e, E::Ld(..)));
        if !t.has(&|e| matches!(e, E::R(_) | E::Cc(..))) && let Some(a) = self.fixed(t) && self.e.is_code(a & !((self.e.arch == Arch::Arm) as u64)) && self.inside(a) { return Some((E::K(0), vec![(0, a)])) }
        let mut cand: Vec<(E, u64)> = vec![]; let mut top: Vec<(E, u8, u64)> = vec![];
        for (c, yes) in &v[1..] {
            let c = if *yes { c.clone() } else { not(c.clone()) };
            let mut all = vec![c]; while let Some(c) = all.pop() { match c { E::Bi(B::And, _, a, b) if truth(&a) && truth(&b) => { all.push(*a); all.push(*b) } E::Bi(B::LeU, w, a, b) => if let E::K(n) = *b { cand.push((un(U::Zx, w, *a), n)) } else if let E::K(n) = *a && n > mask(w) >> 1 { top.push((*b, w, n)) }, E::Bi(B::LtU, w, a, b) => if let E::K(n) = *b && n > 0 { cand.push((un(U::Zx, w, *a), n - 1)) } else if let E::K(n) = *a && n > mask(w) >> 1 && n < mask(w) { top.push((*b, w, n + 1)) }, _ => {} } }
        }
        // A few negative numbers, moved up to start at zero.
        for (x, w, n) in top { cand.push((un(U::Zx, w, crate::tidy::simp(&bi(B::Add, w, x, E::K(n.wrapping_neg() & mask(w))))), mask(w) - n)) }
        fn masks(e: &E, o: &mut Vec<(E, u64)>) { if let E::Bi(B::And, _, _, k) = e && let E::K(m) = **k && m < 1024 && m.count_ones() > 1 { o.push((e.clone(), m)) } if let E::Un(U::Zx, 1, _) = e { o.push((e.clone(), 255)) } if truth(e) && e.known().is_none() { o.push((e.clone(), 1)) } e.parts(&mut |p| masks(p, o)) }
        let sure = cand.len(); masks(t, &mut cand);
        // A whole byte is only taken for the range when nothing in sight compares that value.
        { let mut seen = HashSet::default(); for c in &cand[..sure] { regs(&c.0, &mut seen) } for c in &v[1..] { regs(&c.0, &mut seen) } let mut i = 0; cand.retain(|c| { i += 1; i <= sure || c.1 != 255 || self.bytes && { let mut g = HashSet::default(); regs(&c.0, &mut g); g.is_disjoint(&seen) } }); }
        for (x, n) in cand {
            if n > 4096 || x.known().is_some() { continue }
            let mut forms = vec![x.clone()];
            let mut y = x.clone(); while let E::Un(U::Zx, _, i) = y { y = *i; forms.push(y.clone()) }
            for f in forms {
                if matches!(f, E::K(_)) || !(if direct { t.has(&|e| alike(e, &f)) && t.has(&|e| matches!(e, E::K(a) if self.e.is_code(*a & !((self.e.arch == Arch::Arm) as u64)))) } else { t.has(&|e| matches!(e, E::Ld(a, _) if a.has(&|e| alike(e, &f)))) }) { continue }
                let mut cases = vec![]; let mut good = true;
                let only = match &x { E::Bi(B::And, _, _, m) if **m == E::K(n) => n, _ => u64::MAX }; // `x & 5` is never 2 or 3
                for i in (0..=n).filter(|i| i & !only == 0) {
                    let g = subst(t, &mut |e| if alike(e, &f) { Some(k(i)) } else { None });
                    match self.fixed(&g) { Some(a) if self.e.is_code(a & !((self.e.arch == Arch::Arm) as u64)) && self.inside(a) => cases.push((i, a)), _ => { good = false; break } }
                }
                if good && !cases.is_empty() { return Some((f, cases)) }
            }
        }
        None
    }

    /// Leave out the compiler's check that nothing overwrote the stack: its secret reads as zero.
    fn guard(&mut self) {
        let z = self.ptr(); let e = self.e;
        let stop: HashSet<u64> = e.fixups().iter().filter_map(|(a, f)| match f { crate::elf::Fix::Import { name, .. } if name == "__stack_chk_guard" => Some(*a), crate::elf::Fix::Ptr(p) if e.under(*p).is_some_and(|n| n.contains("stack_chk_guard")) => Some(*a), _ => None }).collect();
        let tp = |p: &E| match p { E::Ld(a, w) if *w == z => { let a = crate::tidy::simp(a); match &a { E::Bi(B::Add, _, b, c) if **b == E::R(TMP + 15) && matches!(**c, E::K(0x28 | 0x14)) => Some(E::K(0)), E::Bi(B::Add, w, b, c) if self.e.arch.ppc() && (**b == E::R(2) && sx(c.known().unwrap_or(0), *w) == -0x7008 || **b == E::R(13) && sx(c.known().unwrap_or(0), *w) == -0x7010) => Some(E::K(0)), _ => None } } _ => None };
        for b in &mut self.b { for s in &mut b.code { each_e(s, &mut |e| { swap(e, &mut |p| tp(p).or_else(|| if *p == E::R(TMP + 15) { Some(E::Name("thread_pointer".into(), vec![])) } else { None })) }) } end_e(&mut b.end, &mut |e| swap(e, &mut |p| tp(p))) }
        let local = |a: u64| e.under(a).is_some_and(|n| n.contains("stack_chk_guard"));
        if stop.is_empty() && !e.secs.iter().any(|s| s.name == ".got") { return }
        // Elsewhere it is reached through a pointer: load the pointer, then the secret.
        for k in 0..self.b.len() { for j in 0..self.b[k].code.len() { if let S::Set(g, E::Ld(a, w)) = self.b[k].code[j].clone() && w == z && let Some(E::Ld(p, _)) = self.path(k, j, (*a).clone()) && p.known().is_some_and(|p| stop.contains(&p) || local(p) || self.read(p, z).is_some_and(local)) { self.b[k].code[j] = S::Set(g, E::K(0)) } } }
    }
    /// Registers whose value on entry follows from the calling convention.
    fn given(&self) -> Vec<(Reg, u64)> {
        match self.e.arch { Arch::Mips => vec![(25, self.f.start)], Arch::Ppc64 => { let mut v = vec![(12, self.f.start)]; if let Some(g) = self.e.secs.iter().find(|s| s.name == ".got") { v.push((2, g.va + 0x8000)) } v } Arch::X86 | Arch::X64 => vec![(crate::x86::CW, 0x37f)], Arch::Riscv64 | Arch::Riscv32 => isa::global_pointer(self.e).map(|g| vec![(3, g)]).unwrap_or_default(), _ => vec![] }
    }
    fn begin(&self, e: &E) -> E { let g = self.given(); if g.is_empty() { return e.clone() } crate::tidy::simp(&subst(e, &mut |p| if let E::R(q) = p { g.iter().find(|x| x.0 == *q).map(|x| E::K(x.1)) } else { None })) }
    /// An expression rewritten in terms of what is known at the start of the block and just before it.
    fn path(&self, at: usize, j: usize, e: E) -> Option<E> {
        let preds = self.preds(); let mut v = vec![(e, true)]; let mut at = at; let mut n = j;
        for _ in 0..8 { for s in self.b[at].code[..n].iter().rev() { if let S::Set(g, x) = s && x.size() < 30 { swap(&mut v[0].0, &mut |p| if *p == E::R(*g) { Some(x.clone()) } else { None }); v[0].0 = crate::tidy::simp(&v[0].0) } if let E::Ld(a, w) = &v[0].0 && let E::K(p) = **a && self.e.is_code(p) && let Some(n) = self.read(p, *w) { v[0].0 = E::K(n) } if v[0].0.size() > 60 { return None } if matches!(&v[0].0, E::Ld(p, _) if p.known().is_some()) { return Some(v[0].0.clone()) } } if at == 0 { let x = self.begin(&v[0].0); if matches!(&x, E::Ld(p, _) if p.known().is_some()) { return Some(x) } } let [p] = preds[at][..] else { break }; if p == at { break } at = p; n = self.b[at].code.len() }
        None
    }

    // Calls ------------------------------------------------------------------------------------------
    /// A function that takes any number of arguments saves all the argument registers first, the floating ones only if `al` says there are some.
    fn variadic(&self, f: Func) -> Option<usize> {
        if self.e.arch != Arch::X64 || self.abi.win { return None }
        let o = self.e.off(f.start)?; let b = self.e.data.get(o..o + 160.min((f.end - f.start) as usize))?;
        let t = b.windows(2).position(|w| w == [0x84, 0xc0]).filter(|t| *t < 96)?; b[t..].windows(3).take(40).position(|w| w == [0x0f, 0x29, 0x44] || w == [0x0f, 0x29, 0x84] || w == [0x0f, 0x29, 0x45] || w == [0x0f, 0x29, 0x85])?;
        let mut ip = f.start; let mut low = 6; for _ in 0..40 { let s = lift::read(self.e, ip, true)?; for x in &s.code { if let S::St(_, E::R(g), 8) = x && let Some(i) = self.abi.gp.iter().position(|q| q == g) { low = low.min(i) } } if s.end && low < 6 { break } ip = s.next }
        (low > 0 && low < 6).then_some(low)
    }
    /// Did it take a function to give something else than it turned out to?
    pub fn misjudged(&self, known: &HashMap<u64, Proto>) -> bool { self.protos.iter().any(|(t, p)| known.get(t).is_some_and(|q| q.ret != p.ret && !(matches!(q.ret, Ret::Int | Ret::Int4) && matches!(p.ret, Ret::Int | Ret::Int4)) || q.wide != p.wide || (q.ints, q.floats, q.regs, q.odd, q.mix, q.short, q.eights, q.pops, q.sse, q.lone) != (p.ints, p.floats, p.regs, p.odd, p.mix, p.short, p.eights, p.pops, p.sse, p.lone) && p.vararg.is_none())) }
    /// What callers have to know about it: one that takes any number of arguments is told apart from one that takes many.
    pub fn outward(&self) -> Proto { match self.variadic(self.f) { Some(n) => Proto { ints: n, vararg: Some(n), odd: 0, lone: 0, mix: 0, ..self.proto }, None => self.proto } }
    pub fn proto_of(&mut self, t: u64) -> Proto {
        let t = if self.e.arch == Arch::Arm { t & !1 } else { t };
        if let Some(n) = self.stub_name(t) && let Some(p) = libc(&n) { return p.0 }
        if let Some(p) = self.protos.get(&t) { return *p }
        if let Some(p) = self.e.known.lock().unwrap().get(&t).copied() { self.protos.insert(t, p); return p }
        let mut p = Proto { ints: self.abi.gp.len().min(4), guess: true, ..Proto::default() };
        if t == self.f.start { return Proto { ints: if self.e.arch == Arch::X86 { p.ints } else { 99 }, pops: self.proto.pops, ..p } }
        if let Some(g) = self.e.func_at(t) && g.start == t {
            // Worked out before, for another caller, and at least as carefully?
            if let Some((q, at)) = self.e.seen.lock().unwrap().get(&t).copied() && at <= self.depth + 1 { self.protos.insert(t, q); return q }
            self.protos.insert(t, p);
            if let Some(n) = self.variadic(g) { p = Proto { ints: n, vararg: Some(n), ..Proto::default() } } else if self.depth < 3 && g.end - g.start < [6000, 1500, 400][self.depth] && let Ok(d) = Dec::deep(self.e, g, self.depth + 1) { p = d.proto; let mut m = self.e.seen.lock().unwrap(); if m.get(&t).is_none_or(|x| x.1 > self.depth + 1) { m.insert(t, (p, self.depth + 1)); } }
        } else if self.stub_name(t).is_some() { p.ints = 99 }
        self.protos.insert(t, p);
        p
    }
    /// Which registers a function writes, whatever it calls included. Compilers look this up for functions of the
    /// same file and keep values in registers the callee happens to leave alone. None when it cannot be told.
    fn writes(&self, t: u64) -> Option<[u64; 4]> { let mut cut = usize::MAX; self.wrote(t, &mut vec![], &mut cut) }
    fn wrote(&self, t: u64, on: &mut Vec<u64>, cut: &mut usize) -> Option<[u64; 4]> {
        let t = if self.e.arch == Arch::Arm { t & !1 } else { t }; if self.stub_name(t).is_some() { return None } if let Some(w) = self.e.wrote.lock().unwrap().get(&t) { return *w }
        // A function that comes back to itself adds nothing new, but one read halfway round is not finished.
        if let Some(i) = on.iter().position(|x| *x == t) { *cut = (*cut).min(i); return Some([0; 4]) }
        let me = on.len(); if me > 6 { return None } on.push(t);
        let w = (|| { let g = self.e.func_at(t).filter(|g| g.start == t && g.end - g.start < 6000)?; let mut w = [0u64; 4]; let mut ip = g.entry();
            fn all(d: &Dec, v: &[S], g: Func, w: &mut [u64; 4], on: &mut Vec<u64>, cut: &mut usize) -> Option<()> { let inside = |t: u64| { let t = if d.e.arch == Arch::Arm { t & !1 } else { t }; t >= g.start && t < g.end };
                for s in v { match s { S::Set(r, _) if *r < 256 => w[*r as usize / 64] |= 1 << (r % 64), S::Call(To::At(t)) => { let x = d.wrote(*t, on, cut)?; for i in 0..4 { w[i] |= x[i] } } S::Call(_) | S::No(_) | S::Jmp(To::Reg(_)) => return None, S::Jmp(To::At(t)) | S::Br(_, t) if !inside(*t) => { let x = d.wrote(*t, on, cut)?; for i in 0..4 { w[i] |= x[i] } } S::If(_, v) => all(d, v, g, w, on, cut)?, _ => {} } } Some(()) }
            while ip & !((self.e.arch == Arch::Arm) as u64) < g.end { let s = lift::read(self.e, ip, true)?; all(self, &s.code, g, &mut w, on, cut)?; if s.next <= ip { return None } ip = s.next } Some(w) })();
        on.pop(); if w.is_none() || *cut >= me { self.e.wrote.lock().unwrap().insert(t, w); if *cut >= me { *cut = usize::MAX } } w
    }
    /// Turn calls into values with arguments, and forget what a call destroys.
    fn finish_calls(&mut self) {
        for k in 0..self.b.len() {
            let mut j = 0;
            while j < self.b[k].code.len() {
                let S::Call(mut t) = self.b[k].code[j].clone() else { j += 1; continue };
                if let To::Reg(e) = &t && let Some(a) = crate::tidy::simp(e).known().or_else(|| self.origin(k, j, e.clone()).and_then(|e| e.known())).or_else(|| self.settled(k, j, e)) && self.e.is_code(if self.e.arch == Arch::Arm { a & !1 } else { a }) { t = To::At(a) }
                if let To::At(a) = t { t = To::At(self.real(a)) }
                if let To::At(a) = &t { self.e.meet(*a); if !matches!(self.b[k].end, End::Stop) && self.final_call(*a) { self.b[k].code.truncate(j + 1); self.ips[k].truncate(j + 1); self.b[k].end = End::Stop; } }
                if let To::At(a) = &t && let Some(out) = self.helper(*a) { let m = out.len(); let ip = self.ips[k][j]; self.b[k].code.splice(j..=j, out); self.ips[k].splice(j..=j, vec![ip; m]); j += m; continue }
                let (tgt, mut p) = match &t { To::At(t) => (match self.stub_name(*t) { Some(n) => Tgt::Name(n), None => Tgt::At(*t) }, self.proto_of(*t)), To::Reg(e) => { let e = crate::tidy::simp(e); let n = self.import(&e).or_else(|| self.origin(k, j, e.clone()).and_then(|e| self.import(&e))); match n { Some(n) => { let p = libc(&n).map_or(Proto { ints: 99, ..Proto::default() }, |p| p.0); (Tgt::Name(n), p) } None => (Tgt::Ptr(e), Proto { ints: 99, ..Proto::default() }) } } };
                // The number of arguments is not known: count the registers set since the last call.
                if p.ints == 99 { let set = self.laid(k, j); p.ints = self.abi.gp.iter().take_while(|r| set.contains(r)).count(); if self.b[k].code[..j].iter().all(|s| !matches!(s, S::Set(_, E::Name(n, _)) if n == "undef" || n.starts_with("call#"))) && k == 0 { p.ints = p.ints.max(self.abi.gp.iter().take(4).filter(|r| set.contains(r)).count()) } }
                if self.e.arch == Arch::X86 { self.stacked(k, j, &tgt, &mut p) }
                let tail = j == 0 && !self.inside(self.b[k].ip); let (tgt, p, mut args) = self.operands(k, j, tgt, p, tail);
                let id = self.calls.len();
                self.calls.push((tgt.clone(), p));
                if let Tgt::Ptr(e) = &tgt { args.push(e.clone()) }
                let rv = 9_950_000 + id as Reg;
                let mut out = vec![S::Set(rv, E::Name(format!("call#{id}"), args))];
                let kept = if let Tgt::At(a) = &tgt { self.writes(*a) } else { None };
                for c in &self.abi.clob { if kept.is_some_and(|w| *c < 256 && w[*c as usize / 64] >> (c % 64) & 1 == 0) { continue } out.push(S::Set(*c, E::Name("undef".into(), vec![E::K(id as u64), E::K(*c as u64)]))) }
                if p.pops > 0 { out.push(S::Set(4, bi(B::Add, 4, r(4), E::K(p.pops as u64)))) }
                match p.ret { Ret::None => {} Ret::Int | Ret::Int4 if p.wide => { let (lo, hi) = if self.e.be { (self.abi.ret2.unwrap(), self.abi.ret) } else { (self.abi.ret, self.abi.ret2.unwrap()) }; out.push(S::Set(lo, un(U::Zx, 4, r(rv)))); out.push(S::Set(hi, bi(B::Shr, 8, r(rv), E::K(32)))) } Ret::Int | Ret::Int4 => out.push(S::Set(self.abi.ret, r(rv))), _ if p.sse => out.push(S::Set(FP, r(rv))), _ => self.fstore(self.abi.fret, r(rv), p.ret == Ret::F8, &mut out) }
                let m = out.len(); let ip = self.ips[k][j];
                self.b[k].code.splice(j..=j, out); self.ips[k].splice(j..=j, vec![ip; m]);
                j += m;
            }
            // A jump through a pointer once the frame is gone is a call in tail position.
            if let End::Lost(e) = self.b[k].end.clone() {
                if let Some(a) = crate::tidy::simp(&e).known().or_else(|| self.origin(k, self.b[k].code.len(), e.clone()).and_then(|e| e.known())) && self.e.is_code(if self.e.arch == Arch::Arm { a & !1 } else { a }) {
                    let a = self.real(a); self.e.meet(a); let p = self.proto_of(a); let id = self.calls.len(); let tgt = match self.stub_name(a) { Some(n) => Tgt::Name(n), None => Tgt::At(if self.e.arch == Arch::Arm { a & !1 } else { a }) };
                    let (tgt, p, args) = self.operands(k, self.b[k].code.len(), tgt, p, true);
                    self.calls.push((tgt, p)); let rv = 9_950_000 + id as Reg; let mut out = vec![S::Set(rv, E::Name(format!("call#{id}"), args))]; for c in &self.abi.clob { out.push(S::Set(*c, undef())) }
                    match p.ret { Ret::None => {} Ret::Int | Ret::Int4 if p.wide => { let (lo, hi) = if self.e.be { (self.abi.ret2.unwrap(), self.abi.ret) } else { (self.abi.ret, self.abi.ret2.unwrap()) }; out.push(S::Set(lo, un(U::Zx, 4, r(rv)))); out.push(S::Set(hi, bi(B::Shr, 8, r(rv), E::K(32)))) } Ret::Int | Ret::Int4 => out.push(S::Set(self.abi.ret, r(rv))), _ if p.sse => out.push(S::Set(FP, r(rv))), _ => self.fstore(self.abi.fret, r(rv), p.ret == Ret::F8, &mut out) }
                    if p.wide { self.wide = true }
                    let ip = self.ips[k].last().copied().unwrap_or((self.b[k].ip, 0)); self.ips[k].extend(vec![ip; out.len()]); self.b[k].code.extend(out);
                    let v = vec![r(self.abi.ret), self.fload(self.abi.fret), self.abi.ret2.map_or(undef(), r), if self.e.arch == Arch::X86 { r(FP) } else { undef() }]; self.b[k].end = End::Ret(Some(E::Name("ret".into(), v))); continue;
                }
                { let mut v = vec![(e.clone(), true)]; for s in self.b[k].code.iter().rev() { if back(&mut v, s).is_none() { break } } let t = crate::tidy::simp(&v[0].0); if t.has(&|x| matches!(x, E::Ld(a, _) if a.has(&|y| matches!(y, E::Bi(B::Mul | B::Shl, ..))))) || t.has(&|x| matches!(x, E::Bi(B::Add, ..))) && t.has(&|x| matches!(x, E::Ld(..))) && !matches!(t, E::Ld(..)) {
                    // A table of functions, jumped through once the frame is gone, is a call in tail position.
                    let zero = crate::tidy::simp(&subst(&t, &mut |p| matches!(p, E::R(_)).then_some(E::K(0)))); let arm = (self.e.arch == Arch::Arm) as u64;
                    let to = self.fixed(&zero).map(|a| a & !arm).filter(|a| self.e.is_code(*a)); let call = to.is_some_and(|a| !self.inside(a) && self.e.func_at(a).is_some_and(|f| f.start == a)) || self.b[k].code.iter().any(|s| matches!(s, S::Set(q, E::Bi(B::Add, _, a, b)) if *q == self.abi.sp && **a == E::R(self.abi.sp) && matches!(**b, E::K(n) if n < 1 << 20)));
                    if !call { self.lost.push("a jump table".into()); continue }
                } }
                let id = self.calls.len();
                // What it is handed is what was put in place here, and whatever this function was given and never touched.
                let touched = |r: Reg| self.b.iter().any(|b| b.code.iter().any(|s| matches!(s, S::Set(q, _) if *q == r))); let n = self.abi.gp.iter().enumerate().take_while(|(i, r)| self.b[k].code.iter().any(|s| matches!(s, S::Set(q, _) if q == *r)) || *i < 4 && !touched(**r)).count();
                let named = self.import(&crate::tidy::simp(&e)).or_else(|| self.origin(k, self.b[k].code.len(), e.clone()).and_then(|e| self.import(&e)));
                let p = named.as_ref().and_then(|n| libc(n)).map_or(Proto { ints: n, ..Proto::default() }, |p| p.0);
                let (t, p, args) = match named { Some(n) => self.operands(k, self.b[k].code.len(), Tgt::Name(n), p, true), None => { let mut a: Vec<E> = self.abi.gp.iter().take(p.ints).map(|g| r(*g)).collect(); a.push(e.clone()); (Tgt::Ptr(e), p, a) } };
                self.calls.push((t, p));
                let rv = 9_950_000 + id as Reg;
                self.b[k].code.push(S::Set(rv, E::Name(format!("call#{id}"), args))); self.b[k].code.push(match p.ret { Ret::None => S::Set(self.abi.ret, undef()), Ret::F4 | Ret::F8 => S::Set(self.abi.fret, r(rv)), _ => S::Set(self.abi.ret, r(rv)) });
                self.b[k].end = End::Ret(None);
            }
            let v = vec![r(self.abi.ret), self.fload(self.abi.fret), self.abi.ret2.map_or(undef(), r), if self.e.arch == Arch::X86 { r(FP) } else { undef() }]; if let End::Ret(x) = &mut self.b[k].end { *x = Some(E::Name("ret".into(), v)) }
        }
    }
    /// Arithmetic the processor lacks is done by small functions every compiler brings along: `__udivdi3`,
    /// `__aeabi_dmul`. Known by name, they turn back into the operator they stand for.
    fn helper(&self, t: u64) -> Option<Vec<S>> {
        // The C library's divisions that give quotient and remainder in two registers.
        if self.ptr() == 8 && !self.abi.win && let Some(r2) = self.abi.ret2 && self.stub_name(t).is_some_and(|n| matches!(n.as_str(), "imaxdiv" | "ldiv" | "lldiv")) { let (a, b) = (r(self.abi.gp[0]), r(self.abi.gp[1])); let t: Reg = match self.e.arch { Arch::X64 => 11, Arch::Arm64 => 16, Arch::Riscv64 => 5, _ => 12 }; return Some(vec![S::Set(t, bi(B::RemS, 8, a.clone(), b.clone())), S::Set(self.abi.ret, bi(B::DivS, 8, a, b)), S::Set(r2, r(t))]) }
        let t = if self.e.arch == Arch::Arm { t & !1 } else { t };
        let n = match self.stub_name(t) { Some(n) => n, None => self.e.under(t)?.to_string() };
        let n = n.rsplit(['.', '$']).next()?; let (z, be) = (self.ptr(), self.e.be);
        // Arguments: l 64-bit number, w 32-bit, d double, f float.
        let n = n.strip_prefix("__")?; let n = n.strip_prefix("gnu_").unwrap_or(n);
        let bin = |o: B, w: u8| move |a: &[E]| bi(o, w, a[0].clone(), a[1].clone());
        type F = Box<dyn Fn(&[E]) -> E>;
        let cmp = |w: u8, nan: u64| -> F { Box::new(move |a: &[E]| { let (x, y) = (a[0].clone(), a[1].clone()); let (lt, eq) = (bi(B::FLt, w, x.clone(), y.clone()), bi(B::FEq, w, x, y)); let m = mask(4); if nan == 1 { E::Sel(Box::new(lt), Box::new(E::K(m)), Box::new(E::Sel(Box::new(eq), Box::new(E::K(0)), Box::new(E::K(1))))) } else { let gt = bi(B::FLt, w, a[1].clone(), a[0].clone()); E::Sel(Box::new(gt), Box::new(E::K(1)), Box::new(E::Sel(Box::new(eq), Box::new(E::K(0)), Box::new(E::K(m))))) } }) };
        let conv = |u: U, w: u8| -> F { Box::new(move |a: &[E]| un(u, w, a[0].clone())) };
        let (args, ret, f): (&str, char, F) = match n {
            "udivdi3" => ("ll", 'l', Box::new(bin(B::DivU, 8))), "divdi3" => ("ll", 'l', Box::new(bin(B::DivS, 8))), "umoddi3" => ("ll", 'l', Box::new(bin(B::RemU, 8))), "moddi3" => ("ll", 'l', Box::new(bin(B::RemS, 8))),
            "aeabi_uldivmod" => ("ll", 'q', Box::new(bin(B::DivU, 8))), "aeabi_ldivmod" => ("ll", 'Q', Box::new(bin(B::DivS, 8))), "aeabi_uidivmod" => ("ww", 'v', Box::new(bin(B::DivU, 4))), "aeabi_idivmod" => ("ww", 'V', Box::new(bin(B::DivS, 4))),
            "udivsi3" | "aeabi_uidiv" => ("ww", 'w', Box::new(bin(B::DivU, 4))), "divsi3" | "aeabi_idiv" => ("ww", 'w', Box::new(bin(B::DivS, 4))), "umodsi3" => ("ww", 'w', Box::new(bin(B::RemU, 4))), "modsi3" => ("ww", 'w', Box::new(bin(B::RemS, 4))),
            "mulsi3" => ("ww", 'w', Box::new(bin(B::Mul, 4))), "muldi3" | "aeabi_lmul" => ("ll", 'l', Box::new(bin(B::Mul, 8))), "ashldi3" | "aeabi_llsl" => ("lw", 'l', Box::new(bin(B::Shl, 8))), "lshrdi3" | "aeabi_llsr" => ("lw", 'l', Box::new(bin(B::Shr, 8))), "ashrdi3" | "aeabi_lasr" => ("lw", 'l', Box::new(bin(B::Sar, 8))),
            "adddf3" | "aeabi_dadd" => ("dd", 'd', Box::new(bin(B::FAdd, 8))), "subdf3" | "aeabi_dsub" => ("dd", 'd', Box::new(bin(B::FSub, 8))), "muldf3" | "aeabi_dmul" => ("dd", 'd', Box::new(bin(B::FMul, 8))), "divdf3" | "aeabi_ddiv" => ("dd", 'd', Box::new(bin(B::FDiv, 8))), "aeabi_drsub" => ("dd", 'd', Box::new(|a: &[E]| bi(B::FSub, 8, a[1].clone(), a[0].clone()))),
            "addsf3" | "aeabi_fadd" => ("ff", 'f', Box::new(bin(B::FAdd, 4))), "subsf3" | "aeabi_fsub" => ("ff", 'f', Box::new(bin(B::FSub, 4))), "mulsf3" | "aeabi_fmul" => ("ff", 'f', Box::new(bin(B::FMul, 4))), "divsf3" | "aeabi_fdiv" => ("ff", 'f', Box::new(bin(B::FDiv, 4))), "aeabi_frsub" => ("ff", 'f', Box::new(|a: &[E]| bi(B::FSub, 4, a[1].clone(), a[0].clone()))),
            "negdf2" | "aeabi_dneg" => ("d", 'd', conv(U::FNeg, 8)), "negsf2" | "aeabi_fneg" => ("f", 'f', conv(U::FNeg, 4)),
            "floatsidf" | "aeabi_i2d" => ("w", 'd', conv(U::SF(8), 4)), "floatunsidf" | "aeabi_ui2d" => ("w", 'd', conv(U::UF(8), 4)), "floatdidf" | "aeabi_l2d" => ("l", 'd', conv(U::SF(8), 8)), "floatundidf" | "aeabi_ul2d" => ("l", 'd', conv(U::UF(8), 8)),
            "floatsisf" | "aeabi_i2f" => ("w", 'f', conv(U::SF(4), 4)), "floatunsisf" | "aeabi_ui2f" => ("w", 'f', conv(U::UF(4), 4)), "floatdisf" | "aeabi_l2f" => ("l", 'f', conv(U::SF(4), 8)), "floatundisf" | "aeabi_ul2f" => ("l", 'f', conv(U::UF(4), 8)),
            "fixdfsi" | "aeabi_d2iz" => ("d", 'w', conv(U::FS(4), 8)), "fixunsdfsi" | "aeabi_d2uiz" => ("d", 'w', conv(U::FU(4), 8)), "fixdfdi" | "aeabi_d2lz" => ("d", 'l', conv(U::FS(8), 8)), "fixunsdfdi" | "aeabi_d2ulz" => ("d", 'l', conv(U::FU(8), 8)),
            "fixsfsi" | "aeabi_f2iz" => ("f", 'w', conv(U::FS(4), 4)), "fixunssfsi" | "aeabi_f2uiz" => ("f", 'w', conv(U::FU(4), 4)), "fixsfdi" | "aeabi_f2lz" => ("f", 'l', conv(U::FS(8), 4)), "fixunssfdi" | "aeabi_f2ulz" => ("f", 'l', conv(U::FU(8), 4)),
            "extendsfdf2" | "aeabi_f2d" => ("f", 'd', conv(U::FF(8), 4)), "truncdfsf2" | "aeabi_d2f" => ("d", 'f', conv(U::FF(4), 8)),
            "eqdf2" | "nedf2" | "ltdf2" | "ledf2" | "cmpdf2" => ("dd", 'w', cmp(8, 1)), "gtdf2" | "gedf2" => ("dd", 'w', cmp(8, 0)), "eqsf2" | "nesf2" | "ltsf2" | "lesf2" | "cmpsf2" => ("ff", 'w', cmp(4, 1)), "gtsf2" | "gesf2" => ("ff", 'w', cmp(4, 0)),
            "unorddf2" | "aeabi_dcmpun" => ("dd", 'w', Box::new(bin(B::FUno, 8))), "unordsf2" | "aeabi_fcmpun" => ("ff", 'w', Box::new(bin(B::FUno, 4))),
            "aeabi_dcmpeq" => ("dd", 'w', Box::new(bin(B::FEq, 8))), "aeabi_dcmplt" => ("dd", 'w', Box::new(bin(B::FLt, 8))), "aeabi_dcmple" => ("dd", 'w', Box::new(bin(B::FLe, 8))), "aeabi_dcmpgt" => ("dd", 'w', Box::new(|a: &[E]| bi(B::FLt, 8, a[1].clone(), a[0].clone()))), "aeabi_dcmpge" => ("dd", 'w', Box::new(|a: &[E]| bi(B::FLe, 8, a[1].clone(), a[0].clone()))),
            "aeabi_fcmpeq" => ("ff", 'w', Box::new(bin(B::FEq, 4))), "aeabi_fcmplt" => ("ff", 'w', Box::new(bin(B::FLt, 4))), "aeabi_fcmple" => ("ff", 'w', Box::new(bin(B::FLe, 4))), "aeabi_fcmpgt" => ("ff", 'w', Box::new(|a: &[E]| bi(B::FLt, 4, a[1].clone(), a[0].clone()))), "aeabi_fcmpge" => ("ff", 'w', Box::new(|a: &[E]| bi(B::FLe, 4, a[1].clone(), a[0].clone()))),
            "bswapsi2" => ("w", 'w', conv(U::Bswap, 4)), "bswapdi2" => ("l", 'l', conv(U::Bswap, 8)), "popcountsi2" => ("w", 'w', conv(U::Pop, 4)), "popcountdi2" => ("l", 'w', conv(U::Pop, 8)), "clzsi2" => ("w", 'w', conv(U::Clz, 4)), "clzdi2" => ("l", 'w', conv(U::Clz, 8)), "ctzsi2" => ("w", 'w', conv(U::Ctz, 4)), "ctzdi2" => ("l", 'w', conv(U::Ctz, 8)),
            _ => return None,
        };
        // Floats travel in whole-number registers only where the processor, or its convention, has no others.
        let soft = matches!(self.e.arch, Arch::Arm) && n.starts_with("aeabi") || self.abi.fp.is_empty() && self.e.arch != Arch::X86 && !(self.e.arch == Arch::Mips && self.e.hard_float());
        let hard = self.e.arch == Arch::Mips && self.e.hard_float();
        if (args.contains(['d', 'f']) || matches!(ret, 'd' | 'f')) && !soft && !hard { return None }
        let place = |i: usize| match self.abi.gp.get(i) { Some(g) => r(*g), None => ld(bi(B::Add, z, r(self.abi.sp), E::K((if self.e.arch == Arch::X86 { 0 } else { self.abi.stack as u64 }) + (i - self.abi.gp.len()) as u64 * z as u64)), z) };
        let even = matches!(self.e.arch, Arch::Arm | Arch::Mips | Arch::Ppc);
        let mut i = 0; let mut v = vec![];
        for (n, c) in args.chars().enumerate() { if hard && matches!(c, 'd' | 'f') { let g = FP + 12 + 2 * n as Reg; v.push(if c == 'd' { self.fload(g) } else { un(U::Zx, 4, r(g)) }) } else if matches!(c, 'l' | 'd') && z == 4 { if even { i += i & 1 } let (a, b) = (place(i), place(i + 1)); let (lo, hi) = if be { (b, a) } else { (a, b) }; v.push(bi(B::Or, 8, un(U::Zx, 4, lo), bi(B::Shl, 8, un(U::Zx, 4, hi), E::K(32)))); i += 2 } else { v.push(if matches!(c, 'w' | 'f') { un(U::Zx, 4, place(i)) } else { place(i) }); i += 1 } }
        let mut out = vec![]; let (t, t2) = (TMP + 13, TMP + 12);
        out.push(S::Set(t, f(&v)));
        let rest = match ret { 'q' => Some((B::RemU, 8)), 'Q' => Some((B::RemS, 8)), 'v' => Some((B::RemU, 4)), 'V' => Some((B::RemS, 4)), _ => None };
        if let Some((o, w)) = rest { out.push(S::Set(t2, bi(o, w, v[0].clone(), v[1].clone()))) }
        for c in &self.abi.clob { out.push(S::Set(*c, undef())) }
        let halves = |t: Reg, a: Reg, b: Reg, out: &mut Vec<S>| { let (lo, hi) = if be { (b, a) } else { (a, b) }; out.push(S::Set(lo, un(U::Zx, 4, r(t)))); out.push(S::Set(hi, bi(B::Shr, 8, r(t), E::K(32)))) };
        match ret { 'd' | 'f' if hard => self.fstore(FP, r(t), ret == 'd', &mut out), 'l' | 'd' | 'q' | 'Q' if z == 4 => { halves(t, self.abi.ret, self.abi.ret2?, &mut out); if rest.is_some() { halves(t2, 2, 3, &mut out) } } 'v' | 'V' => { out.push(S::Set(0, r(t))); out.push(S::Set(1, r(t2))) } 'w' | 'f' if z == 8 && self.e.arch == Arch::Riscv64 => out.push(S::Set(self.abi.ret, un(U::Sx, 4, r(t)))), _ => out.push(S::Set(self.abi.ret, r(t))) }
        Some(out)
    }
    /// A float register; MIPS keeps a double in two of them.
    fn fload(&self, g: Reg) -> E { if self.e.arch == Arch::Mips { bi(B::Or, 8, un(U::Zx, 4, r(g)), bi(B::Shl, 8, un(U::Zx, 4, r(g + 1)), E::K(32))) } else { r(g) } }
    fn fstore(&self, g: Reg, v: E, wide: bool, o: &mut Vec<S>) { if self.e.arch == Arch::Mips && wide { o.push(S::Set(g, un(U::Zx, 4, v.clone()))); o.push(S::Set(g + 1, bi(B::Shr, 8, v, E::K(32)))) } else { o.push(S::Set(g, v)) } }
    /// The arguments of a call at `j` in block `k`, once it is known what the function takes. `tail`: the call is a jump, so a
    /// return address already lies on top of the stack.
    fn operands(&mut self, k: usize, j: usize, mut tgt: Tgt, mut p: Proto, tail: bool) -> (Tgt, Proto, Vec<E>) {
        let z = self.ptr(); let x86 = self.e.arch == Arch::X86; let drop = fortified(&tgt);
        let base = match self.e.arch { Arch::X64 if self.abi.win => 32, Arch::X64 | Arch::X86 => 0, _ => self.abi.stack as u64 } + if tail && matches!(self.e.arch, Arch::X64 | Arch::X86) { z as u64 } else { 0 };
        let (more, floats) = self.further(k, j, &tgt, &p, tail, base);
        let odd = self.stray(p.odd, p.lone); let whole = |two: bool, g: Reg| if two { self.fload(g) } else { r(g) };
        let n = (p.ints - odd.iter().filter(|x| !x.1).count().min(p.ints)).min(40); let lead = (p.mix.trailing_ones() as usize).min(2).min(p.floats); let inr = if x86 { x86_regs(p.regs) } else if self.abi.win { win_gp(p.mix) } else if self.e.arch == Arch::Mips && lead > 0 && !self.abi.fp.is_empty() { mips_gp(lead, [0, 1].map(|i| if p.short >> i & 1 != 0 { 4 } else { 8 })) } else { self.abi.gp }; let regs = inr.len(); let mut at = base;
        let mut args: Vec<E> = (0..n).map(|i| if i < regs { r(inr[i]) } else { let w = if i < 32 && p.eights >> i & 1 != 0 { 8 } else { z }; let e = ld(bi(B::Add, z, r(self.abi.sp), E::K(at)), w); at += w as u64; e }).enumerate().filter(|(i, _)| !drop.contains(i)).map(|x| if x.0 < 32 && p.holes >> x.0 & 1 != 0 { E::K(0) } else { x.1 }).collect();
        if !drop.is_empty() { unfortify(&mut tgt) }
        args.extend(odd.iter().filter(|x| !x.1).map(|x| r(x.0))); args.extend(more); p.ints = args.len();
        let nf = odd.iter().filter(|x| x.1).count(); args.extend(self.fargs(&Proto { floats: p.floats - nf.min(p.floats), ..p })); args.extend(odd.iter().filter(|x| x.1).map(|x| whole(x.2, x.0))); p.floats += floats.len(); args.extend(floats);
        (tgt, p, args)
    }
    /// Registers given a value in block `k` since the last call before step `j`.
    fn laid(&self, mut k: usize, mut j: usize) -> HashSet<Reg> {
        let (mut set, mut gone) = (HashSet::default(), HashSet::default()); let preds = self.preds();
        for _ in 0..4 {
            for s in self.b[k].code[..j].iter().rev() { match s { S::Set(_, E::Name(n, _)) if n.starts_with("call#") => return set, S::Set(q, E::Name(n, _)) if n == "undef" => { gone.insert(*q); } S::Set(q, _) if !gone.contains(q) => { set.insert(*q); } _ => {} } }
            let [p] = preds[k][..] else { break }; if p == k || self.inside(self.b[k].ip) && !matches!(self.b[p].end, End::Go(_)) { break } k = p; j = self.b[k].code.len();
        }
        set
    }
    /// What was last put at `off` bytes above the stack pointer before step `j`, with no call in between.
    fn put(&self, mut k: usize, mut j: usize, off: u64) -> Option<(usize, usize, E, u8)> {
        fn plain(e: &E, z: u8) -> &E { match e { E::Un(U::Zx, w, a) if *w >= z => plain(a, z), e => e } }
        let mut off = off as i64; let sp = self.abi.sp; let z = self.ptr(); let preds = self.preds();
        // A register used as an address, in terms of the stack pointer at that step.
        let via = |k: usize, i: usize, q: Reg| -> Option<i64> { for s in self.b[k].code[..i].iter().rev() { if let S::Set(g, e) = s { if *g == q { return match plain(e, z) { E::R(p) if *p == sp => Some(0), E::Bi(B::Add, _, a, b) if **a == r(sp) => b.known().map(|n| sx(n, z)), _ => None } } if *g == sp { return None } } } None };
        for _ in 0..4 {
            for i in (0..j).rev() { if off < 0 { return None } match &self.b[k].code[i] {
                S::Set(_, E::Name(n, _)) if n.starts_with("call#") => return None, S::Call(_) => return None,
                S::Set(q, e) if *q == sp => match plain(e, z) { E::Bi(o @ (B::Add | B::Sub), _, a, b) if **a == r(sp) && let E::K(n) = **b => { let n = sx(n, z); off += if *o == B::Add { n } else { -n } } _ => return None },
                S::St(a, v, w) => { let at = match plain(a, z) { E::R(q) if *q == sp => Some(0), E::R(q) => via(k, i, *q), E::Bi(B::Add, _, a, b) if **a != r(sp) && let E::R(q) = **a && let E::K(n) = **b => via(k, i, q).map(|o| o + sx(n, z)), E::Bi(B::Add, _, a, b) if **a == r(sp) && let E::K(n) = **b => Some(sx(n, z)), _ => None }; if at == Some(off) {
                    // Registers put aside at the start of the function are not arguments.
                    if k == 0 && let E::R(q) = v && !self.abi.gp.contains(q) && !self.abi.fp.contains(q) && *q != sp && !self.b[0].code[..i].iter().any(|s| matches!(s, S::Set(g, _) if g == q)) && !(self.e.arch == Arch::X86 && matches!(q, 0..=2)) { return None }
                    return Some((k, i, v.clone(), *w)) } }
                _ => {}
            } }
            let [p] = preds[k][..] else { return None }; if p == k { return None } k = p; j = self.b[k].code.len();
        }
        None
    }
    /// What a call hands over beyond the arguments that the function always takes: whole numbers, then floats. A printf
    /// format says exactly; otherwise it is what was put in place since the last call.
    fn further(&mut self, k: usize, j: usize, tgt: &Tgt, p: &Proto, tail: bool, base: u64) -> (Vec<E>, Vec<E>) {
        let none = (vec![], vec![]); let Some(f) = p.vararg.filter(|f| *f > 0) else { return none };
        let z = self.ptr(); let a = self.e.arch; let gp = self.abi.gp; let apple = self.e.format == "Mach-O" && a == Arch::Arm64; let sp = self.abi.sp;
        let name = if let Tgt::Name(n) = tgt { n.trim_end_matches("64") } else { "" };
        let at = |off: u64, w: u8| ld(bi(B::Add, z, r(sp), E::K(off)), w);
        // Argument number `i`, counted in machine words.
        let place = |i: usize| -> Result<Reg, u64> { if apple && i >= f { Err(((i - f) * 8) as u64) } else if i < gp.len() { Ok(gp[i]) } else { Err(base + ((i - gp.len()) * z as usize) as u64) } };
        let value = |s: &Self, i: usize| -> Option<E> { match place(i) { Ok(q) => s.origin(k, j, r(q)).or_else(|| s.once(k, j, r(q))), Err(o) => { let (k, i, v, _) = s.put(k, j, o)?; if let E::K(_) = v { Some(v) } else { s.origin(k, i, v) } } } };
        let known = value(self, f - 1).and_then(|e| e.known());
        let limit = match name { "open" | "openat" => { let make = if self.e.format == "Mach-O" { 0x200 } else if a == Arch::Mips { 0x100 } else { 0x40 }; if known.is_some_and(|f| f & make == 0) { return none } 1 } "fcntl" | "ioctl" => 1, "execl" | "execlp" | "prctl" | "syscall" => 9, _ => 0 };
        let t = facts::Text::new(self.e); let text = known.filter(|_| limit == 0).and_then(|a| t.c(a).or_else(|| t.short(a).map(|s| s.into())));
        let Some(text) = text else {
            // Count what is in place.
            let set = self.laid(k, j);
            let touched = |q: Reg| self.b.iter().any(|b| b.code.iter().any(|s| matches!(s, S::Set(x, _) if *x == q)));
            let n = (f..f + if limit > 0 { limit } else { 12 }).take_while(|i| match place(*i) { Ok(q) => set.contains(&q) || tail && *i < 4 && !touched(q), Err(o) => self.put(k, j, o).is_some() }).count();
            let ints = (f..f + n).map(|i| match place(i) { Ok(q) => r(q), Err(o) => at(o, z) }).collect();
            let fl = if a == Arch::X64 && !self.abi.win && limit == 0 { self.origin(k, j, r(0)).and_then(|e| e.known()).map_or(0, |n| (n & 255).min(8) as usize) } else { 0 };
            return (ints, self.abi.fp.iter().take(fl).map(|g| self.fload(*g)).collect())
        };
        let kinds = format_kinds(&text, name.contains("scanf"), self.e.format == "PE");
        let (mut ints, mut floats) = (vec![], vec![]); let be = self.e.be;
        let small = |e: E, c: char| if c == 'i' && z == 8 { un(U::Zx, 4, e) } else { e };
        let pair = |x: E, y: E| { let (lo, hi) = if be { (y, x) } else { (x, y) }; bi(B::Or, 8, un(U::Zx, 4, lo), bi(B::Shl, 8, un(U::Zx, 4, hi), E::K(32))) };
        // Some systems hand floats over in registers of their own, the others in the same row as everything else.
        let apart = !apple && (a == Arch::X64 && !self.abi.win || matches!(a, Arch::Arm64 | Arch::Ppc | Arch::Ppc64));
        let (mut i, mut fp, mut over) = (f, 0, 0u64);
        for c in kinds {
            if c == 'D' { self.lost.push("a long double handed to a function that takes any number of arguments".into()); break }
            let double = c == 'd'; let eight = z == 4 && matches!(c, 'd' | 'q');
            if apart {
                if double { if fp < self.abi.fp.len() { floats.push(self.fload(self.abi.fp[fp])); fp += 1 } else { if z == 4 { over = over.next_multiple_of(8) } floats.push(at(base + over, 8)); over += 8 } continue }
                if eight { i += i & 1; if i + 1 < gp.len() { ints.push(pair(r(gp[i]), r(gp[i + 1]))); i += 2 } else { i = gp.len(); over = over.next_multiple_of(8); ints.push(at(base + over, 8)); over += 8 } continue }
                if i < gp.len() { ints.push(small(r(gp[i]), c)); i += 1 } else { ints.push(small(at(base + over, z), c)); over += z as u64 }
                continue
            }
            let e = if eight { if a != Arch::X86 { i += i & 1 } let e = match (place(i), place(i + 1)) { (Ok(x), Ok(y)) => pair(r(x), r(y)), (Err(o), _) => at(o, 8), _ => break }; i += 2; e } else { let e = match place(i) { Ok(q) => r(q), Err(o) => at(o, z) }; i += 1; small(e, c) };
            if double { floats.push(e) } else { ints.push(e) }
        }
        (ints, floats)
    }
    /// 32-bit x86 passes arguments on the stack: work out how many there are from the pushes before the
    /// call and from who cleans up after it.
    fn stacked(&self, at: usize, j: usize, tgt: &Tgt, p: &mut Proto) {
        if matches!(tgt, Tgt::At(_)) || p.ints != 99 && matches!(tgt, Tgt::Name(n) if libc(n).is_some()) { return }
        let code = &self.b[at].code;
        // What the caller does to the stack pointer straight after.
        let mut after = 0i64;
        for s in &code[j + 1..] { match s { S::Call(_) => break, S::St(a, ..) if *a == r(4) => break, S::Set(4, E::Bi(o @ (B::Add | B::Sub), _, a, b)) if **a == r(4) && let E::K(n) = **b => { let n = sx(n, 4) * if *o == B::Add { 1 } else { -1 }; after = n; break } S::Set(4, _) => break, _ => {} } }
        // Values in a row on top of the stack, down to the first registers put aside at the start of the function.
        let mut pushed = 0usize; let mut own: HashSet<Reg> = HashSet::default(); let mut wide = 0u32; let mut row = 0usize;
        while pushed < 24 && let Some((b, i, v, w)) = self.put(at, j, pushed as u64 * 4) {
            if b == 0 && let E::R(q @ (3 | 5 | 6 | 7)) = v && !self.b[0].code[..i].iter().any(|s| matches!(s, S::Set(g, _) if *g == q)) && own.insert(q) { break }
            if w == 8 { wide |= 1 << row; pushed += 2 } else { pushed += 1 } row += 1
        }
        let import = matches!(tgt, Tgt::Name(_));
        let quick = self.e.format == "PE" && (after <= 0 || import && after == -(pushed as i64) * 4);
        if after > 0 { p.ints = if import || pushed == 0 { (after / 4) as usize } else { pushed.min((after / 4) as usize) } }
        else if after < 0 && pushed == 0 { p.ints = (-after / 4) as usize; p.pops = (-after) as u32 }
        else { p.ints = pushed; if quick { p.pops = pushed as u32 * 4 } }
        p.ints = p.ints.min(24);
        if wide != 0 { let mut left = p.ints; let mut n = 0; while left > 0 { left = left.saturating_sub(if wide >> n & 1 != 0 { 2 } else { 1 }); n += 1 } p.ints = n; p.eights = wide }
    }
    /// 32-bit machines hand back 64 bits in two registers. The second one was filled for the caller if
    /// this function itself never looks at it again.
    fn pair(&mut self) {
        let Some(second) = self.abi.ret2.filter(|_| self.ptr() == 4) else { return };
        let keep: Vec<End> = self.b.iter().map(|b| b.end.clone()).collect();
        for b in &mut self.b { if let End::Ret(Some(E::Name(_, v))) = &mut b.end { v[2] = undef() } }
        let (_, out) = self.live();
        let hi = !self.e.be;
        for (i, b) in self.b.iter().enumerate() {
            let mut l = out[i].clone(); { let mut e = b.end.clone(); end_e(&mut e, &mut |e| regs(e, &mut l)); }
            // Looked at only to see whether the sum of the low halves carried: still a result.
            let mut hard = l.contains(&second);
            for (j, s) in b.code.iter().enumerate().rev() {
                if let S::Set(q, e) = s {
                    if *q == second && (!l.contains(q) || !hard && matches!(b.end, End::Ret(_))) && !is_undef(e) {
                        // The spare half of a multiplication or a division says nothing.
                        let mut e = e.clone(); for s in b.code[..j].iter().rev().take(6) { if let S::Set(t, x) = s && *t >= TMP && *t < TMP + 16 && e.has(&|p| *p == E::R(*t)) { e = subst(&e, &mut |p| (*p == E::R(*t)).then(|| x.clone())) } }
                        let spare = e.has(&|x| matches!(x, E::Bi(B::RemS | B::RemU, ..) | E::Div2(..))) || hi && e.has(&|x| matches!(x, E::Bi(B::Mul, 8, ..))) && !e.has(&|x| matches!(x, E::Bi(B::Shr, 8, ..))) || matches!(e, E::R(q) if q >= 9_950_000 && q < VAL);
                        if !spare { self.wide = true }
                    }
                    l.remove(q); if *q == second { hard = false }
                }
                { fn count(e: &E, g: Reg, inside: bool, o: &mut bool) { match e { E::R(q) if *q == g => *o |= !inside, E::Bi(B::LtU | B::Eq | B::Ne | B::LeU, _, a, b) => { count(a, g, true, o); count(b, g, true, o) } e => e.parts(&mut |p| count(p, g, false, o)) } } let mut s = s.clone(); each_e(&mut s, &mut |e| count(e, second, false, &mut hard)); }
                if let S::Fl(c, _) = s { l.remove(&(CODES + *c as Reg)); }
                let mut s = s.clone(); each_e(&mut s, &mut |e| regs(e, &mut l)); vec_regs(&s, &mut l);
            }
        }
        for (b, e) in self.b.iter_mut().zip(keep) { b.end = e }
        // On another way out the second half may be what a call left there: then that function gives eight bytes as well.
        if self.wide {
            let preds = self.preds(); let mut seen = HashSet::default(); let mut work: Vec<usize> = (0..self.b.len()).filter(|k| matches!(self.b[*k].end, End::Ret(_))).collect(); let mut found = vec![];
            while let Some(k) = work.pop() { if !seen.insert(k) { continue } match self.b[k].code.iter().rev().find_map(|s| if let S::Set(q, e) = s && *q == second { Some(e) } else { None }) { Some(E::Name(n, v)) if n == "undef" => if let Some(E::K(id)) = v.first() && let Some((Tgt::At(a), p)) = self.calls.get(*id as usize) && !p.guess && !p.wide { found.push(if self.e.arch == Arch::Arm { a & !1 } else { *a }) }, Some(_) => {} None => work.extend(&preds[k]) } }
            for a in found { if self.e.pairs.lock().unwrap().insert(a) { self.learned = true; self.e.known.lock().unwrap().remove(&a); self.e.seen.lock().unwrap().clear(); } }
        }
    }
    /// 32-bit x86: ecx or edx read before being set means they came in as arguments.
    fn quick(&mut self) {
        if self.e.arch != Arch::X86 { return }
        self.sweep();
        // Writing one byte of a register keeps the others: that alone does not make it an argument.
        let keep: Vec<Vec<S>> = self.b.iter().map(|b| b.code.clone()).collect();
        for b in &mut self.b { for s in &mut b.code { if let S::Set(q, e @ E::Bi(B::Or, ..)) = s { let q = *q; swap(e, &mut |p| if matches!(p, E::Bi(B::And, _, a, m) if **a == E::R(q) && m.known().is_some_and(|m| m & 0xff == 0 || m & 0xff00 == 0)) { Some(E::K(0)) } else { None }) } } }
        for b in &mut self.b { for s in &mut b.code { if let S::Set(q, e) = s { let q = *q; swap(e, &mut |p| if let E::Sel(_, x, y) = p && [(x, y), (y, x)].iter().any(|(x, y)| x.has(&|z| matches!(z, E::Un(U::Clz | U::Ctz, ..))) && matches!(crate::tidy::simp(y), E::R(g) if g == q) || matches!(&***y, E::Un(U::Zx, _, i) if **i == E::R(q)) && x.has(&|z| matches!(z, E::Un(U::Clz | U::Ctz, ..)))) { Some(E::K(0)) } else { None }) } } }
        // A second value going out in edx is only looked at to see whether there is one.
        let ends: Vec<End> = self.b.iter_mut().map(|b| if matches!(b.end, End::Ret(_)) { std::mem::replace(&mut b.end, End::Ret(None)) } else { b.end.clone() }).collect();
        let (ins, _) = self.live();
        for (b, e) in self.b.iter_mut().zip(ends) { b.end = e }
        for (b, c) in self.b.iter_mut().zip(keep) { b.code = c }
        // Compilers hand arguments to a file's own functions in registers: some in eax, edx and ecx, others in ecx and edx.
        let has = |q: Reg| ins[0].contains(&q);
        self.quick = if has(0) { if has(1) { 5 } else if has(2) { 4 } else { 3 } } else if has(2) { 2 } else if has(1) { 1 } else { 0 };
        self.abi.gp = x86_regs(self.quick);
        self.abi.fp = (0..(0..3).rev().find(|n| has(FP + n)).map_or(0, |n| n + 1)).map(|n| FP + n).collect();
    }
    fn float_after(&self) -> bool {
        let preds = self.preds();
        self.b.iter().enumerate().all(|(k, b)| { let End::Ret(Some(E::Name(_, v))) = &b.end else { return true }; let mut fl = HashSet::default(); if let Some(e) = v.get(1) { regs(e, &mut fl) } let mut k = k;
            for _ in 0..4 { for s in self.b[k].code.iter().rev() { if let S::Set(q, e) = s { if fl.contains(q) { return !matches!(e, E::Name(..)) } if *q == self.abi.ret { return false } } } let [p] = preds[k][..] else { return false }; if p == k { return false } k = p } false })
    }
    fn set_last(&self) -> Option<u8> {
        let preds = self.preds(); let mut seen: HashSet<(usize, Reg)> = HashSet::default(); let mut any = false; let mut w = 0;
        let mut work: Vec<(usize, Reg)> = vec![];
        for (k, b) in self.b.iter().enumerate() { if let End::Ret(Some(E::Name(_, v))) = &b.end { any = true; match v.get(1) { Some(E::R(q)) => work.push((k, *q)), Some(E::Un(U::Zx, 4, a)) if let E::R(q) = **a => work.push((k, q)), _ => return None } } }
        'next: while let Some((k, q)) = work.pop() {
            if !seen.insert((k, q)) { continue }
            for s in self.b[k].code.iter().rev() {
                if let S::Set(g, e) = s && *g == q { if matches!(e, E::Name(..)) { return None } w = w.max(if matches!(e, E::Ld(_, 4)) || matches!(e, E::Un(U::Zx, 4, _)) { 4 } else if *e == E::K(0) { 0 } else { 8 }); continue 'next }
                let mut u = HashSet::default(); let mut t = s.clone(); each_e(&mut t, &mut |e| regs(e, &mut u)); vec_regs(s, &mut u); if u.contains(&q) { return None }
            }
            if preds[k].is_empty() { return None } for p in &preds[k] { work.push((*p, q)) }
        }
        any.then_some(w)
    }
    /// Registers read before anything sets them that are not where arguments normally come in. ARM64 hands over the address for
    /// a large result in x8, and compilers make up rules of their own between the functions of one file.
    fn strays(&mut self) {
        let a = self.e.arch; if a.x86() { return }
        self.sweep();
        let ends: Vec<End> = self.b.iter_mut().map(|b| if matches!(b.end, End::Ret(_)) { std::mem::replace(&mut b.end, End::Ret(None)) } else { b.end.clone() }).collect();
        let (ins, _) = self.live(); let known = self.given(); let ours: &[Reg] = match a { Arch::Arm => &[11, 13, 14, 15], Arch::Arm64 => &[18, 29, 30, 31], Arch::Riscv64 | Arch::Riscv32 => &[0, 1, 2, 3, 4], Arch::Mips => &[0, 1, 25, 26, 27, 28, 29, 30, 31], _ => &[0, 1, 2, 12, 13] };
        let mut v: Vec<Reg> = ins[0].iter().copied().filter(|g| *g < FP + 32 && self.abi.clob.contains(g) && !self.abi.gp.contains(g) && !self.abi.fp.contains(g) && !(a == Arch::Arm && *g >= FP) && !(a == Arch::Mips && self.abi.fp.contains(&(g & !1))) && !ours.contains(g) && !known.iter().any(|k| k.0 == *g)).collect();
        v.retain(|g| { let u = self.entry_use(*g); u.all || u.lo || u.hi });
        for (b, e) in self.b.iter_mut().zip(ends) { b.end = e }
        // Many at once is code that does something else altogether, like switching between threads.
        if v.len() <= 8 { self.odd = v.iter().fold(0, |m, g| m | 1 << g) }
        if a == Arch::Mips { for g in &v { if *g >= FP && self.entry_use(*g).float { self.lone |= 1 << ((*g - FP) / 2) } } }
    }
    /// Windows on x64 and 32-bit MIPS number all arguments in one row, and a float takes the place of a whole number.
    fn row(&mut self) {
        let mips = self.e.arch == Arch::Mips && !self.abi.fp.is_empty(); if !mips && !self.abi.win { return }
        self.sweep();
        let read = |g: Reg| { let u = self.entry_use(g); u.all || u.lo || u.hi };
        if mips {
            let w = |g: Reg| if read(g + 1) { 8 } else if read(g) { 4 } else { 0 }; let (mut a, b) = (w(FP + 12), w(FP + 14)); if a == 0 { a = b }
            let n = (b > 0) as usize + (a > 0) as usize; self.mix = [0, 1, 3][n]; self.mipsw = [a, b]; self.abi.fp.truncate(n); self.abi.gp = mips_gp(n, self.mipsw);
        } else {
            self.mix = (0..4).filter(|i| read(FP + *i as Reg) && !read(self.abi.gp[*i])).fold(0, |m, i| m | 1 << i);
            self.abi.gp = win_gp(self.mix); self.abi.fp = (0..4).filter(|i| self.mix >> i & 1 != 0).map(|i| FP + i as Reg).collect();
        }
    }
    /// The parameters those registers make: the register, whether it is a float, and whether it takes the next one too.
    fn stray(&self, odd: u64, lone: u16) -> Vec<(Reg, bool, bool)> {
        let mut o = vec![]; let mut g = 0; while g < 64 { if odd >> g & 1 != 0 { let two = self.e.arch == Arch::Mips && g >= 32 && g & 1 == 0 && odd >> (g + 1) & 1 != 0 && lone >> ((g - 32) / 2) & 1 == 0; o.push((g as Reg, g >= 32, two)); if two { g += 1 } } g += 1 } o
    }
    /// How the value an eight-byte register held at the start is read: whole, or in halves, and by float operations?
    fn entry_use(&self, q: Reg) -> Use {
        fn look(e: &E, q: Reg, fl: bool, u: &mut Use) {
            let is = |e: &E| *e == E::R(q);
            match e {
                E::R(x) => if *x == q { u.all = true },
                E::Un(o, 4, a) if is(a) => { u.lo = true; u.float |= fl || !matches!(o, U::Zx | U::Sx | U::Neg | U::Not) } E::Bi(o, 4, a, b) if is(a) || is(b) => { u.lo = true; u.float |= o.float(); for x in [a, b] { if !is(x) { look(x, q, o.float(), u) } } } E::Bi(B::Shr, 8, a, b) if is(a) && **b == E::K(32) => { u.hi = true; u.float |= fl }
                E::Un(U::Zx, 4, a) if matches!(&**a, E::Bi(B::Shr, 8, a, b) if is(a) && **b == E::K(0)) => { u.lo = true; u.float |= fl }
                E::Bi(B::And, 8, a, b) if is(a) && matches!(**b, E::K(0xffff_ffff | 0xffff_ffff_0000_0000)) => {}
                E::Bi(o, w, ..) if o.float() => e.parts(&mut |p| look(p, q, *w == 4, u)), E::Un(U::FF(_) | U::FS(_) | U::FU(_) | U::FX(_) | U::FSqrt | U::FNeg | U::FAbs, w, _) | E::Fma(w, _) => e.parts(&mut |p| look(p, q, *w == 4, u)),
                E::Un(U::Zx, ..) | E::Bi(B::Shl | B::Or, ..) => e.parts(&mut |p| look(p, q, fl, u)),
                _ => e.parts(&mut |p| look(p, q, false, u)),
            }
        }
        let mut out = Use::default(); let u = &mut out;
        // (block, low half replaced, high half replaced)
        let mut seen: HashSet<(usize, bool, bool)> = HashSet::default(); let mut work = vec![(0usize, false, false)];
        'path: while let Some((k, mut lo, mut hi)) = work.pop() {
            if !seen.insert((k, lo, hi)) { continue }
            let mut add = |e: &E, narrow: bool, lo: bool, hi: bool| { let mut x = Use::default(); let e = crate::tidy::simp(e); if narrow && e == E::R(q) { x.lo = true } else { look(&e, q, false, &mut x) } if lo { x.lo = false } if hi { x.hi = false } if lo && hi { return } if x.all && !lo && !hi { u.all = true } u.lo |= x.lo || x.all && !lo && hi; u.hi |= x.hi || x.all && lo; u.float |= x.float && (x.lo || x.hi) };
            for s in &self.b[k].code {
                match s {
                    S::Set(_, e) => add(e, false, lo, hi), S::St(a, v, w) => { add(a, false, lo, hi); add(v, *w == 4, lo, hi) } S::Fl(_, f) => { add(&f.a, false, lo, hi); add(&f.b, false, lo, hi); add(&f.c, false, lo, hi) }
                    S::Vec(o) => { if [o.a, o.b].iter().any(|x| (FP + x == q || FP + HI + x == q) && *x < 32) { add(&E::R(q), false, lo, hi) } if FP + o.d == q || FP + HI + o.d == q { continue 'path } }
                    S::If(e, _) => add(e, false, lo, hi), _ => {}
                }
                if let S::Set(g, e) = s && *g == q { if e.has(&|p| matches!(p, E::Bi(B::And, 8, a, b) if **a == E::R(q) && **b == E::K(0xffff_ffff_0000_0000))) { lo = true } else if e.has(&|p| matches!(p, E::Bi(B::And, 8, a, b) if **a == E::R(q) && **b == E::K(0xffff_ffff))) { hi = true } else { continue 'path } if lo && hi { continue 'path } }
            }
            if let End::If(e, ..) | End::Switch(e, ..) = &self.b[k].end { add(e, false, lo, hi) }
            for t in self.succ(k) { work.push((t, lo, hi)) }
        }
        out
    }
    /// ARM hands floats over in d0 to d7, or in the halves of those: see which are read before being set, and how.
    fn vfp(&mut self) {
        if self.e.arch != Arch::Arm || self.abi.fp.is_empty() { return }
        self.sweep();
        let uses: Vec<Use> = (0..8usize).map(|n| self.entry_use(FP + (n / 2) as Reg + if n & 1 != 0 { HI } else { 0 })).collect();
        // Halves that no float operation touches are a double taken apart.
        let split = |u: &Use| !u.all && (u.lo || u.hi) && (u.float || !(u.lo && u.hi));
        let last = uses.iter().rposition(|u| u.all || u.lo || u.hi); let after = |n: usize| uses[n + 1..].iter().any(split);
        let mut v = vec![];
        for n in 0..last.map_or(0, |n| n + 1) {
            let u = &uses[n]; let q = FP + (n / 2) as Reg + if n & 1 != 0 { HI } else { 0 };
            if split(u) { v.push((q, 1, 4)); if u.hi || after(n) { v.push((q, 2, 4)) } } else { v.push((q, 0, 8)) }
        }
        self.vfpar = v; self.abi.fp = vec![]; self.halves();
    }
    /// ARM's single floats live in the halves of its double registers. Where a register is never used whole, its halves
    /// become registers of their own.
    fn halves(&mut self) {
        const UP: u64 = 0xffff_ffff_0000_0000;
        for n in 0..16u16 {
            let q = FP + n as Reg / 2 + if n & 1 != 0 { HI } else { 0 }; let (lo, hi) = (400 + n as Reg * 2, 401 + n as Reg * 2);
            let is = |e: &E| *e == E::R(q); let four = |x: Reg| un(U::Zx, 4, r(x));
            let conv = |e: &mut E| -> bool {
                *e = crate::tidy::simp(e);
                for _ in 0..3 { swap(e, &mut |p| match p { E::Bi(B::Shr, 8, a, b) if is(a) && **b == E::K(32) => Some(four(hi)), E::Un(o, 4, a) if is(a) => Some(E::Un(*o, 4, Box::new(r(lo)))), E::Bi(o, 4, a, b) if is(a) || is(b) => { let f = |x: &E| Box::new(if is(x) { four(lo) } else { x.clone() }); Some(E::Bi(*o, 4, f(a), f(b))) } _ => None }); }
                !e.has(&|p| *p == E::R(q))
            };
            let mut ok = true; let mut new: Vec<Vec<S>> = vec![]; let mut any = false;
            'all: for b in &self.b {
                let mut o = vec![];
                for s in &b.code {
                    if let S::Set(g, e) = s && *g == q {
                        any = true; let e = crate::tidy::simp(e);
                        if is_undef(&e) { o.push(S::Set(lo, e.clone())); o.push(S::Set(hi, e)); continue }
                        if let E::R(c) = e && c >= 9_950_000 && self.calls.get((c - 9_950_000) as usize).is_some_and(|x| x.1.ret == Ret::F4) { o.push(S::Set(lo, e)); o.push(S::Set(hi, undef())); continue }
                        if let E::Bi(B::Or, 8, a, b) = &e {
                            let keep = |x: &E, m: u64| matches!(x, E::Bi(B::And, 8, a, k) if is(a) && **k == E::K(m)) || m == 0xffff_ffff && matches!(x, E::Un(U::Zx, 4, a) if is(a));
                            if let Some(x) = if keep(a, UP) { Some(b) } else if keep(b, UP) { Some(a) } else { None } { let mut x = (**x).clone(); ok &= conv(&mut x); o.push(S::Set(lo, un(U::Zx, 4, x))); continue }
                            if let Some(x) = if keep(a, 0xffff_ffff) { Some(b) } else if keep(b, 0xffff_ffff) { Some(a) } else { None } && let E::Bi(B::Shl, 8, x, k) = &**x && **k == E::K(32) { let mut x = (**x).clone(); ok &= conv(&mut x); o.push(S::Set(hi, un(U::Zx, 4, x))); continue }
                        }
                        ok = false; break 'all
                    }
                    if let S::Vec(v) = s && [v.a, v.b, v.d].iter().any(|x| *x < 32 && (FP + x == q || FP + HI + x == q)) { ok = false; break 'all }
                    let mut s = s.clone(); if let S::St(_, v, 4) = &mut s && is(v) { *v = r(lo) }
                    each_e(&mut s, &mut |e| ok &= conv(e)); if !ok { break 'all } o.push(s);
                }
                new.push(o);
            }
            if !ok || !any && !self.vfpar.iter().any(|x| x.0 == q && x.1 > 0) { continue }
            let mut ends: Vec<End> = self.b.iter().map(|b| b.end.clone()).collect();
            for e in &mut ends { if let End::Ret(Some(E::Name(_, v))) = e { for x in v { if is(x) { *x = four(lo) } } continue } end_e(e, &mut |e| ok &= conv(e)) }
            if !ok { continue }
            for ((b, c), e) in self.b.iter_mut().zip(new).zip(ends) { b.code = c; b.end = e }
            for x in &mut self.vfpar { if x.0 == q && x.1 > 0 { *x = (if x.1 == 2 { hi } else { lo }, 0, 4) } }
        }
        for k in 0..self.b.len() { let ip = self.ips[k].last().copied().unwrap_or((self.b[k].ip, 0)); self.ips[k].resize(self.b[k].code.len(), ip) }
    }
    /// The float registers a call hands over.
    fn fargs(&self, p: &Proto) -> Vec<E> {
        if self.e.arch == Arch::X86 { return (0..p.floats.min(3)).map(|n| if p.short >> n & 1 != 0 { un(U::Zx, 4, r(FP + n as Reg)) } else { r(FP + n as Reg) }).collect() }
        if self.abi.win { return (0..4).filter(|i| p.mix >> i & 1 != 0).enumerate().map(|(k, i)| if p.short >> k & 1 != 0 { un(U::Zx, 4, r(FP + i as Reg)) } else { r(FP + i as Reg) }).chain((4..8).filter(|i| p.mix >> i & 1 != 0).map(|i| ld(bi(B::Add, 8, r(4), E::K(i as u64 * 8)), 8))).take(p.floats).collect() }
        if self.e.arch != Arch::Arm || self.abi.fp.is_empty() { return self.abi.fp.iter().take(p.floats).enumerate().map(|(i, g)| { let e = self.fload(*g); if p.short >> i.min(31) & 1 != 0 && self.e.arch != Arch::Mips { un(U::Zx, 4, e) } else { e } }).collect() }
        // ARM fills d0 to d7, and puts single floats in the first free half.
        let mut taken = 0u32; let mut o = vec![];
        for i in 0..p.floats.min(16) { let n = if p.short >> i.min(31) & 1 != 0 { 1 } else { 2 }; let Some(at) = (0..16 / n).map(|k| k * n).find(|k| taken >> k & ((1 << n) - 1) == 0) else { break }; taken |= ((1 << n) - 1) << at;
            let q = r(FP + (at / 4) as Reg + if at & 2 != 0 { HI } else { 0 }); o.push(if n == 2 { q } else if at & 1 == 0 { un(U::Zx, 4, q) } else { bi(B::Shr, 8, q, E::K(32)) }) }
        o
    }
    /// The constant a register holds if every write to it in the whole function agrees.
    fn once(&self, at: usize, j: usize, e: E) -> Option<E> {
        let mut e = e; for s in self.b[at].code[..j].iter().rev() { if let S::Set(q, x) = s { if is_undef(x) { if e == r(*q) { return None } } else { e = crate::tidy::simp(&subst(&e, &mut |p| (*p == E::R(*q)).then(|| x.clone()))) } } }
        let E::R(q) = e else { return e.known().map(k) };
        let mut o: Option<E> = None;
        for b in &self.b { for s in &b.code { if let S::Set(p, x) = s && *p == q { let x = crate::tidy::simp(x); match x { E::K(_) if o.as_ref().is_none_or(|y| *y == x) => o = Some(x), E::Ld(..) => {} E::R(q) if q == TMP + 9 => {} x if is_undef(&x) => {} _ => return None } } } }
        o
    }
    /// The constant something comes to before statement `j`, going through saved registers and stack slots.
    fn settled(&self, at: usize, j: usize, e: &E) -> Option<u64> {
        let preds = self.preds(); let fold = |v: &E| { let mut v = crate::tidy::simp(v); for _ in 0..4 { let n = subst(&v, &mut |p| if let E::Ld(a, w) = p && let E::K(a) = **a && *w == self.ptr() { self.read(a, *w).map(E::K) } else { None }); if n == v { break } v = crate::tidy::simp(&n) } v };
        let mut v = vec![(e.clone(), true)];
        for s in self.b[at].code[..j].iter().rev() {
            if let S::Call(_) = s { if self.abi.clob.iter().any(|c| v[0].0.has(&|p| *p == E::R(*c))) { return None } continue }
            back(&mut v, s)?; v[0].0 = fold(&v[0].0); if let E::K(a) = v[0].0 { return Some(a) } if v[0].0.size() > 40 { return None }
        }
        let mut lost = false; let e = subst(&v[0].0, &mut |p| { let leaf = match p { E::R(_) => true, E::Ld(a, w) if *w == self.ptr() => matches!(&**a, E::Bi(B::Add, _, b, c) if matches!((&**b, &**c), (E::R(_), E::K(_)))) || matches!(&**a, E::R(_)), _ => false }; if !leaf { return None } let h = self.held(&preds, at, 0, p); lost |= h.is_none() && matches!(p, E::R(_)); h.map(E::K) });
        if lost { return None }
        fold(&e).known()
    }
    /// What a register holds just before statement `j` of block `at`, as far back as is certain.
    /// Work out what is known, with addresses that sit beside the code read in.
    fn folded(&self, e: &E) -> E {
        let mut x = crate::tidy::simp(e);
        for _ in 0..3 { if matches!(x, E::Ld(..)) || !x.has(&|p| matches!(p, E::Ld(a, _) if a.known().is_some())) { break } x = crate::tidy::simp(&subst(&x, &mut |p| if let E::Ld(a, w) = p && let E::K(a) = **a && *w == self.ptr() { self.read(a, *w).map(E::K) } else { None })) }
        x
    }
    /// The library function whose address the loader puts where this reads.
    fn import(&self, e: &E) -> Option<String> { let mut e = e; while let E::Un(U::Zx, w, a) = e && *w >= self.ptr() { e = a } if let E::Ld(a, _) = e { a.known().and_then(|a| self.stub_name(a)) } else { None } }
    fn origin(&self, at: usize, j: usize, e: E) -> Option<E> {
        let preds = self.preds();
        let mut v = vec![(e, true)]; let mut at = at; let mut n = j;
        for _ in 0..6 {
            for s in self.b[at].code[..n].iter().rev() { back(&mut v, s)?; let x = self.folded(&v[0].0); if let E::K(_) = x { return Some(x) } if self.import(&x).is_some() { return Some(x) } if let E::Ld(a, w) = &x && let E::K(a) = **a && *w == self.ptr() && let Some(p) = self.read(a, *w) { return Some(k(p)) } if x.size() > 60 { return None } v[0].0 = x }
            if at == 0 { let x = self.folded(&self.begin(&v[0].0)); if let E::K(_) = x { return Some(x) } if self.import(&x).is_some() { return Some(x) } if let E::Ld(a, w) = &x && let E::K(a) = **a && *w == self.ptr() && let Some(p) = self.read(a, *w) { return Some(k(p)) } }
            let [p] = preds[at][..] else { return None };
            if p == at { return None }
            at = p; n = self.b[at].code.len();
        }
        None
    }

    // The stack --------------------------------------------------------------------------------------
    /// Find what each register is relative to the stack pointer on entry, then give stack slots names.
    fn frame(&mut self) {
        let z = self.ptr(); let sp = self.abi.sp;
        fn off(e: &E, st: &HashMap<Reg, i64>, z: u8) -> Option<i64> { match e { E::R(SP0) => Some(0), E::R(q) => st.get(q).copied(), E::Bi(B::Add, _, a, b) => { let (x, y) = (off(a, st, z), off(b, st, z)); match (x, y, &**a, &**b) { (Some(x), _, _, E::K(k)) => Some(x + sx(*k, z)), (_, Some(y), E::K(k), _) => Some(y + sx(*k, z)), _ => None } } E::Bi(B::Sub, _, a, b) => { let x = off(a, st, z)?; b.known().map(|k| x - sx(k, z)) } E::Bi(B::And, _, a, b) if b.known().is_some_and(|k| sx(k, z) < 0 && sx(k, z) >= -256) => off(a, st, z), E::Un(U::Zx, w, a) if *w == z => off(a, st, z), _ => None } }
        let n = self.b.len();
        let mut ins: Vec<Option<HashMap<Reg, i64>>> = vec![None; n];
        ins[0] = Some(HashMap::from_iter([(sp, 0)]));
        let mut work: VecDeque<usize> = VecDeque::from([0]); let mut low = 0i64;
        while let Some(k) = work.pop_front() {
            let mut st = ins[k].clone().unwrap();
            for s in &self.b[k].code { if let S::Set(r, e) = s { match off(e, &st, z) { Some(o) => { if *r == sp { low = low.min(o) } st.insert(*r, o); } None => { st.remove(r); } } } }
            for t in self.succ(k) { let new = match &ins[t] { None => st.clone(), Some(o) => o.iter().filter(|(r, v)| st.get(r) == Some(v)).map(|(r, v)| (*r, *v)).collect() }; if ins[t].as_ref() != Some(&new) { ins[t] = Some(new); if !work.contains(&t) { work.push_back(t) } } }
        }
        // Functions that call nothing may use 128 bytes below the stack pointer.
        if self.e.arch == Arch::X64 && !self.abi.win && !self.b.iter().any(|b| b.code.iter().any(|s| matches!(s, S::Call(_)))) { low -= 128 }
        let at = |o: i64| bi(B::Add, z, r(SP0), k(o as u64 & mask(z)));
        for k in 0..n {
            let Some(mut st) = ins[k].clone() else { continue };
            let mut code = std::mem::take(&mut self.b[k].code);
            for s in &mut code {
                each_e(s, &mut |e| { swap(e, &mut |p| match p { E::R(q) => st.get(q).map(|o| at(*o)), _ => None }); *e = crate::tidy::simp(e) });
                if let S::Set(r, e) = s { match off(e, &st, z) { Some(o) => { *e = at(o); st.insert(*r, o); } None => { st.remove(r); } } }
            }
            self.b[k].code = code;
            end_e(&mut self.b[k].end, &mut |e| { swap(e, &mut |p| match p { E::R(q) => st.get(q).map(|o| at(*o)), _ => None }) });
        }
        self.sweep();
        // Every use of a stack address: read or written directly, or let out.
        let mut acc: BTreeSet<(i64, u8)> = BTreeSet::new(); let mut free: BTreeSet<i64> = BTreeSet::new();
        fn spot(e: &E, z: u8) -> Option<i64> { match e { E::R(SP0) => Some(0), E::Un(U::Zx, w, a) if *w >= z => spot(a, z), E::Bi(B::Add, _, a, b) if **a == E::R(SP0) => b.known().map(|k| sx(k, z)), _ => None } }
        /// A stack address plus something only known when running: the constant part.
        fn mixed(e: &E, z: u8) -> Option<(i64, Vec<E>)> { fn walk(e: &E, z: u8, sp: &mut usize, c: &mut i64, o: &mut Vec<E>) { match e { E::R(SP0) => *sp += 1, E::K(k) => *c = c.wrapping_add(sx(*k, z)), E::Bi(B::Add, w, a, b) if *w == z => { walk(a, z, sp, c, o); walk(b, z, sp, c, o) } e => o.push(e.clone()) } } if !matches!(e, E::Bi(B::Add, w, ..) if *w == z) { return None } let (mut n, mut c, mut o) = (0, 0, vec![]); walk(e, z, &mut n, &mut c, &mut o); (n == 1 && !o.is_empty()).then_some((c, o)) }
        thread_local! { static DYN: std::cell::RefCell<BTreeSet<i64>> = const { std::cell::RefCell::new(BTreeSet::new()) }; /** How far apart the elements of such a place are. */ static STEP: std::cell::RefCell<BTreeMap<i64, i64>> = const { std::cell::RefCell::new(BTreeMap::new()) }; static REGS: std::cell::RefCell<BTreeMap<Reg, i64>> = const { std::cell::RefCell::new(BTreeMap::new()) }; } STEP.with(|d| d.borrow_mut().clear());
        fn step(v: &[E]) -> i64 { v.iter().map(|e| match e { E::R(q) => REGS.with(|d| d.borrow().get(q).copied().unwrap_or(1)), E::Bi(B::Shl, _, _, k) => k.known().filter(|k| *k < 16).map_or(0, |k| 1 << k), E::Bi(B::Mul, _, _, k) => k.known().filter(|k| *k < 1 << 16).unwrap_or(0) as i64, _ => 1 }).max().unwrap_or(0) }
        DYN.with(|d| d.borrow_mut().clear());
        fn uses(e: &E, z: u8, acc: &mut BTreeSet<(i64, u8)>, free: &mut BTreeSet<i64>) { if let Some((c, rest)) = mixed(e, z) { DYN.with(|d| d.borrow_mut().insert(c)); STEP.with(|d| { let mut d = d.borrow_mut(); let s = d.entry(c).or_insert(0); *s = (*s).max(step(&rest)) }); for x in &rest { uses(x, z, acc, free) } return } if let E::Ld(a, w) = e && let Some(o) = spot(a, z) { acc.insert((o, *w)); return } if let Some(o) = spot(e, z) { free.insert(o); return } e.parts(&mut |p| uses(p, z, acc, free)) }
        for b in &mut self.b { REGS.with(|d| d.borrow_mut().clear()); for s in &mut b.code { if let S::St(a, v, w) = s && let Some(o) = spot(a, z) { acc.insert((o, *w)); if !(self.e.arch.ppc() && spot(v, z) == Some(0)) { uses(v, z, &mut acc, &mut free) } } else { each_e(s, &mut |e| uses(e, z, &mut acc, &mut free)) } if let S::Set(q, e) = s { let n = step(std::slice::from_ref(e)); REGS.with(|d| d.borrow_mut().insert(*q, n)); } } end_e(&mut b.end, &mut |e| uses(e, z, &mut acc, &mut free)) }
        // An index that starts below the array it is for (`a[i - 1]`): the array is the next thing up.
        for o in DYN.with(|d| d.borrow().clone()) { let known = |x: i64| free.contains(&x) || acc.iter().any(|a| a.0 == x); if known(o) || free.is_empty() && acc.is_empty() { free.insert(o); continue } let up = free.iter().copied().chain(acc.iter().map(|a| a.0)).filter(|x| *x > o && *x <= o + 16).min(); free.insert(up.unwrap_or(o)); }
        // Fields of one array of structures: the same distance apart, and less than that from each other.
        { let v: Vec<(i64, i64)> = STEP.with(|d| d.borrow().iter().map(|x| (*x.0, *x.1)).collect()); let mut i = 0; while i < v.len() { let mut j = i + 1; while j < v.len() && v[i].1 > 8 && v[j].1 == v[i].1 && v[j].0 - v[i].0 < v[i].1 && free.contains(&v[i].0) { free.remove(&v[j].0); j += 1 } i = j } }
        // A pointer that starts in the frame and walks down, as when digits are written last one first: the array lies below where it starts.
        { let pre = self.preds(); let mut down: BTreeSet<i64> = BTreeSet::new();
          for k in 0..n { let mut set: HashSet<Reg> = HashSet::default(); for s in &self.b[k].code { if let S::Set(q, e) = s { if !set.contains(q) && let E::Bi(B::Add, _, a, c) = e && **a == E::R(*q) && let E::K(c) = **c && (-64..0).contains(&sx(c, z)) && *q != self.abi.sp {
                let mut work = pre[k].clone(); let mut seen: HashSet<usize> = HashSet::from_iter([k]); let last = |k: usize| self.b[k].code.iter().rev().find_map(|s| if let S::Set(p, e) = s && p == q { Some(e.clone()) } else { None });
                let mut steps = 0; while let Some(p) = work.pop() { steps += 1; if steps > 40 { break } if !seen.insert(p) { continue } match last(p) { Some(e) => if let Some(o) = spot(&e, z) && o < 0 { down.insert(o); }, None => work.extend(&pre[p]) } } } set.insert(*q); } } }
          for o in down { let lo = acc.iter().filter(|a| a.0 < o && a.0 + a.1 as i64 <= o).map(|a| a.0 + a.1 as i64).chain(free.iter().filter(|x| **x < o).map(|x| x + 8)).max().unwrap_or(low).max(low).min(o); if lo < o { free.insert(lo); free.remove(&o); } } }
        // Slots that only keep a register's old value for the way out are not variables.
        let mut saved: HashSet<i64> = HashSet::default();
        { let mut hit: Vec<HashSet<Reg>> = vec![HashSet::default(); n]; let own: Vec<HashSet<Reg>> = self.b.iter().map(|b| b.code.iter().filter_map(|s| if let S::Set(r, _) = s { Some(*r) } else { None }).collect()).collect();
          loop { let mut any = false; for k in 0..n { let o: HashSet<Reg> = hit[k].union(&own[k]).copied().collect(); for t in self.succ(k) { let was = hit[t].len(); hit[t].extend(&o); any |= hit[t].len() != was } } if !any { break } }
          let mut at0: HashMap<i64, Reg> = HashMap::default();
          for k in 0..n { let mut set = hit[k].clone(); for s in &self.b[k].code { match s { S::Set(r, _) => { set.insert(*r); } S::St(a, E::R(q), w) if *w == z || *q >= FP => if let Some(o) = spot(a, z) && !set.contains(q) && !self.abi.gp.contains(q) && !self.abi.fp.contains(q) { at0.insert(o, *q); }, _ => {} } } }
          for (o, q) in at0 { let mut good = true; let mut stores = 0; for b in &mut self.b { for s in &mut b.code { if let S::St(a, _, _) = s && spot(a, z) == Some(o) { stores += 1 } if let S::Set(d, E::Ld(a, w)) = s && spot(a, z) == Some(o) && (*d == q || Some(q) == self.abi.lr) && (*w == z || q >= FP) { continue } let mut a2 = BTreeSet::new(); let mut f2 = BTreeSet::new(); if let S::St(a, v, _) = s { if spot(a, z).is_none() { uses(a, z, &mut a2, &mut f2) } uses(v, z, &mut a2, &mut f2) } else { each_e(s, &mut |e| uses(e, z, &mut a2, &mut f2)) } if a2.iter().any(|x| x.0 == o) || f2.contains(&o) { good = false } } } if good && stores >= 1 { saved.insert(o); } } }
        let incoming = self.abi.stack;
        // Stack memory whose address gets out runs up to the next such address, saved register or the frame's edge.
        let mut bufs: Vec<Buf> = vec![];
        let edge = |o: i64| free.iter().copied().filter(|x| *x > o).chain(saved.iter().copied().filter(|x| *x > o)).chain((o < 0).then_some(0)).min();
        for o in &free { if *o >= 0 && self.e.arch.x86() && *o < incoming { continue } let end = edge(*o).unwrap_or(o + 64); bufs.push(Buf { at: *o, len: end - o }) }
        // Neighbours that overlap in odd ways are kept as memory too, unless they fit one register.
        let mut groups: Vec<(i64, i64)> = vec![];
        for (o, w) in &acc { if bufs.iter().any(|b| *o >= b.at && *o < b.at + b.len) { continue } match groups.last_mut() { Some(g) if *o < g.1 => g.1 = g.1.max(o + *w as i64), _ => groups.push((*o, o + *w as i64)) } }
        let mut slots: HashMap<i64, (i64, i64)> = HashMap::default();
        for g in groups { if g.1 - g.0 > 8 { bufs.push(Buf { at: g.0, len: g.1 - g.0 }) } else { for o in g.0..g.1 { slots.insert(o, g); } } }
        let be = self.e.be;
        let id = |g: (i64, i64)| (SLOT as i64 + g.0.clamp(-3_900_000, 3_900_000)) as Reg;
        for b in &mut self.b {
            let fix = |e: &mut E| swap(e, &mut |p| if let E::Ld(a, w) = p && let Some(o) = spot(a, z) && let Some(g) = slots.get(&o) { let sh = if be { g.1 - o - *w as i64 } else { o - g.0 }; Some(un(U::Zx, *w, bi(B::Shr, 8, r(id(*g)), k(sh as u64 * 8)))) } else { None });
            for s in &mut b.code {
                if let S::St(a, v, w) = s && let Some(o) = spot(a, z) && let Some(g) = slots.get(&o) {
                    fix(v); let sh = if be { g.1 - o - *w as i64 } else { o - g.0 } as u64 * 8; let v = un(U::Zx, *w, v.clone());
                    *s = S::Set(id(*g), if g.1 - g.0 == *w as i64 { v } else { bi(B::Or, 8, bi(B::And, 8, r(id(*g)), k(!(mask(*w) << sh) & mask((g.1 - g.0) as u8))), bi(B::Shl, 8, v, k(sh))) });
                } else { each_e(s, &mut |e| fix(e)) }
            }
            end_e(&mut b.end, &mut |e| fix(e));
        }
        // Memory of the caller's that holds arguments, but is used as plain memory: put the arguments there first.
        let mut first = vec![];
        for b in &bufs { let z = z as i64; if b.at + b.len <= incoming { continue } let from = b.at.max(incoming); let from = incoming + (from - incoming) / z * z; let mut o = from; while o < b.at + b.len { if o >= b.at && !slots.contains_key(&o) && (o == from || acc.iter().any(|(x, w)| *x < o + z && x + *w as i64 > o)) && !self.params.iter().any(|p| p.0 == id((o, o + z))) { let q = id((o, o + z)); self.params.push((q, false)); first.push(S::St(at(o), r(q), z as u8)) } o += z } }
        if !first.is_empty() { let m = first.len(); let ip = (self.b[0].ip, 0); self.b[0].code.splice(0..0, first); self.ips[0].splice(0..0, vec![ip; m]); }
        // Arguments passed on the stack.
        for (o, g) in &slots { if *o == g.0 && *o >= incoming { self.params.push((id(*g), g.1 - g.0 == 8 && z == 4)) } }
        // Two arguments of four bytes whose place is used again for something of eight.
        for i in 0..self.params.len() { let (g, wide) = self.params[i]; if wide && !self.entry_use(g).all { self.params[i].1 = false; self.params.push((g + 4, false)); self.twins.push(g) } }
        self.params.sort();
        bufs.sort_by_key(|b| b.at); bufs.dedup_by_key(|b| b.at);
        self.bufs = bufs;
    }
    /// Drop register writes nothing reads.
    fn sweep(&mut self) {
        for _ in 0..6 {
            let (_, out) = self.live();
            let mut any = false;
            for k in 0..self.b.len() {
                let mut l = out[k].clone(); let mut e = self.b[k].end.clone(); end_e(&mut e, &mut |e| regs(e, &mut l));
                let mut keep = vec![];
                for mut s in std::mem::take(&mut self.b[k].code).into_iter().rev() {
                    if let S::Set(r, e) = &s && !l.contains(r) && !e.has(&|x| matches!(x, E::Name(n, _) if n.starts_with("call#") || n.starts_with("movs") || n.starts_with("stos"))) { any = true; continue }
                    if let S::Fl(c, _) = &s { if !l.remove(&(CODES + *c as Reg)) { any = true; continue } }
                    if let S::Set(r, _) = &s { l.remove(r); }
                    each_e(&mut s, &mut |e| regs(e, &mut l));
                    if let S::Fl(..) | S::Vec(_) = &s { vec_regs(&s, &mut l) }
                    keep.push(s);
                }
                keep.reverse(); self.b[k].code = keep;
            }
            if !any { break }
        }
    }
    fn live(&self) -> (Vec<HashSet<Reg>>, Vec<HashSet<Reg>>) {
        let n = self.b.len();
        let (mut gen_, mut kill) = (vec![HashSet::default(); n], vec![HashSet::default(); n]);
        for k in 0..n {
            let (g, d) = (&mut gen_[k], &mut kill[k]);
            for s in &self.b[k].code { let mut u = HashSet::default(); let mut s = s.clone(); each_e(&mut s, &mut |e| regs(e, &mut u)); vec_regs(&s, &mut u); g.extend(u.difference(d).copied().collect::<Vec<_>>()); if let S::Fl(c, _) = &s { d.insert(CODES + *c as Reg); } if let S::Set(r, _) = s { d.insert(r); } if let S::Vec(o) = &s { d.insert(FP + o.d); d.insert(FP + HI + o.d); } }
            let mut u = HashSet::default(); let mut e = self.b[k].end.clone(); end_e(&mut e, &mut |e| regs(e, &mut u)); g.extend(u.difference(d).copied().collect::<Vec<_>>());
        }
        let (mut i, mut o) = (gen_.clone(), vec![HashSet::default(); n]);
        loop {
            let mut any = false;
            for k in (0..n).rev() { let mut x: HashSet<Reg> = HashSet::default(); for s in self.succ(k) { x.extend(&i[s]) } if x.len() != o[k].len() { any = true; for r in &x { if !kill[k].contains(r) { i[k].insert(*r); } } o[k] = x } }
            if !any { return (i, o) }
        }
    }

    // Condition codes --------------------------------------------------------------------------------
    /// Replace condition codes by the operands of whatever set them.
    fn flags(&mut self) {
        type K = Option<Option<(Fo, u8)>>; // not reached yet; one known operation or several
        let n = self.b.len();
        let mut ins: Vec<[K; 8]> = vec![[None; 8]; n]; ins[0] = [Some(None); 8];
        let mut work: VecDeque<usize> = VecDeque::from([0]);
        while let Some(k) = work.pop_front() {
            let mut st = ins[k];
            for s in &self.b[k].code { if let S::Fl(c, f) = s { st[*c as usize] = Some(Some((f.op, f.w))) } }
            for t in self.succ(k) { let mut new = ins[t]; for c in 0..8 { new[c] = match (new[c], st[c]) { (None, x) | (x, None) => x, (Some(a), Some(b)) if a == b => Some(a), _ => Some(None) } } if new != ins[t] { ins[t] = new; if !work.contains(&t) { work.push_back(t) } } }
        }
        // Conditions wanted where several operations may have set them.
        let mut wanted: BTreeSet<(u8, C)> = BTreeSet::new();
        fn see(e: &E, st: &[K; 8], o: &mut BTreeSet<(u8, C)>) { if let E::Cc(c, s) = e && matches!(st[*s as usize], None | Some(None)) { o.insert((*s, *c)); } e.parts(&mut |p| see(p, st, o)) }
        for k in 0..n { let mut st = ins[k]; for s in &self.b[k].code { let mut t = s.clone(); each_e(&mut t, &mut |e| see(e, &st, &mut wanted)); if let S::Fl(c, f) = s { st[*c as usize] = Some(Some((f.op, f.w))) } } let mut e = self.b[k].end.clone(); end_e(&mut e, &mut |e| see(e, &st, &mut wanted)) }
        let reg = |s: u8, c: C| FLAG + s as Reg * 32 + c as Reg;
        for k in 0..n {
            let mut st = ins[k];
            let fix = |e: &mut E, st: &[K; 8]| swap(e, &mut |p| if let E::Cc(c, s) = p { Some(match st[*s as usize] { Some(Some((op, w))) => E::Of(*c, Box::new(Fl { op, w, a: r(FA + *s as Reg), b: r(FB + *s as Reg), c: r(FC + *s as Reg) })), _ => r(reg(*s, *c)) }) } else { None });
            let mut out = vec![];
            for mut s in std::mem::take(&mut self.b[k].code) {
                each_e(&mut s, &mut |e| fix(e, &st));
                if let S::Fl(c, f) = s {
                    let s = c as Reg;
                    out.extend([S::Set(290, f.a), S::Set(291, f.b), S::Set(292, f.c)]);
                    for (q, x) in &wanted { if *q == c { out.push(S::Set(reg(c, *x), E::Of(*x, Box::new(Fl { op: f.op, w: f.w, a: r(290), b: r(291), c: r(292) })))) } }
                    out.extend([S::Set(FA + s, r(290)), S::Set(FB + s, r(291)), S::Set(FC + s, r(292))]);
                    st[c as usize] = Some(Some((f.op, f.w)));
                } else { out.push(s) }
            }
            self.b[k].code = out;
            end_e(&mut self.b[k].end, &mut |e| fix(e, &st));
        }
        self.sweep();
    }
    /// Whole-register vector operations become one value per half.
    fn vectors(&mut self) {
        for k in 0..self.b.len() {
            let mut out = vec![];
            for s in std::mem::take(&mut self.b[k].code) {
                let S::Vec(o) = s else { out.push(s); continue };
                let g = |n: Reg| if n == Reg::MAX { [E::K(0), E::K(0)] } else if n >= 100 { [r(293), r(294)] } else { let n = if n >= 32 { n + 96 - 32 } else { n }; [r(FP + n), r(FP + HI + n)] };
                let args: Vec<E> = [g(o.a), g(o.b), g(o.d)].concat();
                if let Some((lo, hi)) = plain_vector(&o, &g(o.a), &g(o.b), &g(o.d)) {
                    let hi = if o.n <= 8 && o.imm >> 63 == 0 { E::K(0) } else { hi }; let d = g(o.d); let (E::R(dl), E::R(dh)) = (&d[0], &d[1]) else { continue };
                    out.push(S::Set(295, crate::tidy::simp(&lo))); out.push(S::Set(*dh, crate::tidy::simp(&hi))); out.push(S::Set(*dl, r(295))); continue;
                }
                // Operands the operation never looks at would only add noise, or worse, garbage.
                let mut args = args; if !reads_old(&o) { args[4] = E::K(0); args[5] = E::K(0) }
                let id = self.vops.len(); self.vops.push((*o).clone());
                out.push(S::Set(295, E::Name(format!("vec#{id}.0"), args.clone()))); out.push(S::Set(296, if o.n <= 8 && o.imm >> 63 == 0 { E::K(0) } else { E::Name(format!("vec#{id}.1"), args) }));
                let d = g(o.d); for (d, t) in d.iter().zip([295, 296]) { if let E::R(d) = d { out.push(S::Set(*d, r(t))) } }
            }
            self.b[k].code = out;
        }
        self.sweep();
    }

    // Single assignment ------------------------------------------------------------------------------
    pub fn order(&self) -> Vec<usize> { let mut seen = vec![false; self.b.len()]; let mut o = vec![]; let mut st = vec![(0usize, 0usize)]; seen[0] = true; while let Some((k, i)) = st.pop() { let s = self.succ(k); if i < s.len() { st.push((k, i + 1)); if !seen[s[i]] { seen[s[i]] = true; st.push((s[i], 0)) } } else { o.push(k) } } o.reverse(); o }
    /// Drop blocks nothing reaches, and number the rest in reading order.
    pub fn compact(&mut self) {
        let o = self.order(); let mut to = vec![usize::MAX; self.b.len()]; for (n, k) in o.iter().enumerate() { to[*k] = n }
        let mut old: Vec<Option<Blk>> = std::mem::take(&mut self.b).into_iter().map(Some).collect();
        self.b = o.iter().map(|k| old[*k].take().unwrap()).collect();
        for b in &mut self.b {
            match &mut b.end { End::Go(a) => *a = to[*a], End::If(_, a, c) => { *a = to[*a]; *c = to[*c] } End::Switch(_, v, d) => { for x in v { x.1 = to[x.1] } if *d != usize::MAX { *d = to[*d] } } _ => {} }
            for p in &mut b.phi { p.1.retain_mut(|x| { x.0 = to[x.0]; x.0 != usize::MAX }) }
        }
    }
    /// Immediate dominators, for blocks in reading order.
    pub fn doms(&self) -> Vec<usize> {
        let p = self.preds(); let n = self.b.len(); let o = self.order(); let mut num = vec![usize::MAX; n]; for (i, k) in o.iter().enumerate() { num[*k] = i }
        let mut d = vec![usize::MAX; n]; d[0] = 0;
        loop { let mut any = false; for &k in &o[1..] { let mut x = usize::MAX; for &q in &p[k] { if d[q] == usize::MAX { continue } if x == usize::MAX { x = q; continue } let (mut a, mut b) = (q, x); while a != b { while num[a] > num[b] { a = d[a] } while num[b] > num[a] { b = d[b] } } x = a } if d[k] != x { d[k] = x; any = true } } if !any { return d } }
    }
    fn ssa(&mut self) -> Result<(), String> {
        self.compact();
        // The entry must have no way back in, so that its values exist once.
        if !self.preds()[0].is_empty() { let mut b = Blk { ip: self.b[0].ip, code: vec![], d: vec![], end: End::Go(1), phi: vec![] }; std::mem::swap(&mut b, &mut self.b[0]); self.b.insert(1, b); self.b[0].end = End::Go(1); for k in 1..self.b.len() { match &mut self.b[k].end { End::Go(a) => *a += 1, End::If(_, a, c) => { *a += 1; *c += 1 } End::Switch(_, v, d) => { for x in v { x.1 += 1 } if *d != usize::MAX { *d += 1 } } _ => {} } } }
        let n = self.b.len();
        let (ins, _) = self.live(); let preds = self.preds(); let dom = self.doms();
        let mut front: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
        for k in 0..n { if preds[k].len() > 1 { for &p in &preds[k] { let mut x = p; while x != dom[k] { front[x].insert(k); if x == dom[x] { break } x = dom[x] } } } }
        let mut sets: BTreeMap<Reg, BTreeSet<usize>> = BTreeMap::new();
        for k in 0..n { for s in &self.b[k].code { if let S::Set(r, _) = s { sets.entry(*r).or_default().insert(k); } } }
        let mut need: Vec<Vec<Reg>> = vec![vec![]; n];
        for (r, at) in &sets { let mut work: Vec<usize> = at.iter().copied().collect(); let mut has = HashSet::default(); while let Some(k) = work.pop() { for &f in &front[k] { if ins[f].contains(r) && has.insert(f) { need[f].push(*r); work.push(f) } } } }
        // Values on entry.
        let mut top: HashMap<Reg, E> = HashMap::default();
        let mut stack: Vec<(Reg, bool)> = std::mem::take(&mut self.params);
        // Arguments never read still take a place.
        if let Some(&(last, _)) = stack.last() { let z = self.ptr() as Reg; let first = (SLOT as i64 + self.abi.stack) as Reg; let mut o = first; while o < last && (last - first) / z < 60 { let end = stack.iter().filter(|x| x.0 <= o).map(|x| x.0 + if x.1 { 8 } else { z }).max().unwrap_or(0); if end <= o { stack.push((o, false)) } o += z } stack.sort(); }
        for (q, v) in self.given() { top.insert(q, k(v)); }
        let mut order: Vec<Reg> = self.abi.gp.to_vec(); order.extend(stack.iter().map(|x| x.0)); order.extend(&self.abi.fp);
        let odd = self.stray(self.odd, self.lone); let at = order.len() - self.abi.fp.len(); order.splice(at..at, odd.iter().filter(|x| !x.1).map(|x| x.0));
        for g in &order { let v = self.next; self.next += 1; if stack.iter().any(|x| x.0 == *g && x.1) { self.wides.insert(v); } if self.e.arch == Arch::Mips && self.abi.fp.contains(g) { top.insert(*g, un(U::Zx, 4, r(v))); top.insert(*g + 1, bi(B::Shr, 8, r(v), E::K(32))); } else { top.insert(*g, r(v)); } self.params.push((v, self.abi.fp.contains(g))) }
        let mut late = vec![]; for (g, _, two) in odd.iter().filter(|x| x.1) { let v = self.next; self.next += 1; if *two { top.insert(*g, un(U::Zx, 4, r(v))); top.insert(*g + 1, bi(B::Shr, 8, r(v), E::K(32))); } else { top.insert(*g, r(v)); } if self.e.arch == Arch::Mips { self.fwide.insert(v, if *two { 8 } else { 4 }); } late.push((v, true)) }
        if self.e.arch == Arch::Mips { let f: Vec<Reg> = self.params.iter().filter(|p| p.1).map(|p| p.0).collect(); for (v, w) in f.into_iter().zip(self.mipsw) { self.fwide.insert(v, w); } }
        for g in std::mem::take(&mut self.twins) { let four = |q: Reg| un(U::Zx, 4, top.get(&q).cloned().unwrap_or(E::K(0))); let (lo, hi) = if self.e.be { (four(g + 4), four(g)) } else { (four(g), four(g + 4)) }; top.insert(g, bi(B::Or, 8, lo, bi(B::Shl, 8, hi, E::K(32)))); }
        for (q, part, wide) in std::mem::take(&mut self.vfpar) { let v = self.next; self.next += 1; self.params.push((v, true)); self.fwide.insert(v, wide); let x = match part { 0 => r(v), 1 => un(U::Zx, 4, r(v)), _ => bi(B::Or, 8, top.get(&q).cloned().unwrap_or(E::K(0)), bi(B::Shl, 8, un(U::Zx, 4, r(v)), E::K(32))) }; top.insert(q, x); }
        self.params.extend(late);
        let kids: Vec<Vec<usize>> = { let mut v = vec![vec![]; n]; for k in 1..n { v[dom[k]].push(k) } v };
        let mut work: Vec<(usize, HashMap<Reg, E>)> = vec![(0, top.clone())];
        let mut phis: Vec<Vec<(Reg, Reg)>> = vec![vec![]; n];
        for k in 0..n { for g in &need[k] { let v = self.next; self.next += 1; phis[k].push((*g, v)); self.b[k].phi.push((v, vec![])) } }
        while let Some((k, mut cur)) = work.pop() {
            for (g, v) in &phis[k] { cur.insert(*g, r(*v)); }
            let look = |cur: &HashMap<Reg, E>, g: Reg| cur.get(&g).cloned().unwrap_or_else(|| if g == SP0 { r(SP0) } else { undef() });
            let code = std::mem::take(&mut self.b[k].code);
            for mut s in code {
                // What a register held before the function began means nothing; inside a sum it may as well be zero.
                let part = |e: &mut E| { swap(e, &mut |p| match p { E::R(g) if *g < VAL => Some(look(&cur, *g)), _ => None }); if !is_undef(e) { swap(e, &mut |p| (is_undef(p) && !matches!(p, E::Name(_, v) if !v.is_empty())).then_some(E::K(0))) } };
                each_e(&mut s, &mut |e| part(e));
                match s {
                    S::Set(g, e) => {
                        if let E::Name(n, v) = &e && let Some(id) = n.strip_prefix("call#") { let id: usize = id.parse().unwrap(); let (t, _) = self.calls[id].clone(); let mut v = v.clone(); let t = if let Tgt::Ptr(_) = t { Tgt::Ptr(v.pop().unwrap()) } else { t };
                            // What an earlier call destroyed cannot be an argument.
                            if self.calls[id].1.guess { while v.last().is_some_and(is_undef) { v.pop(); } self.calls[id].1.ints = v.len(); } let x = self.next; self.next += 1; self.b[k].d.push(D::Call(Some(x), t, v)); cur.insert(g, r(x)); continue }
                        if let E::Name(n, v) = &e && (n.starts_with("movs") || n.starts_with("stos")) { let w = n[4..].parse::<u64>().unwrap() / 8; let mut v = v.clone(); if w > 1 { v[2] = bi(B::Mul, 8, v[2].clone(), E::K(w)) } let t = if n.starts_with('m') { "memcpy" } else if w == 1 || v[1] == E::K(0) { "memset" } else { "fill" }; if t == "fill" { v.push(E::K(w)) } self.b[k].d.push(D::Call(None, Tgt::Name(t.into()), v)); continue }
                        if matches!(e, E::K(_) | E::R(_)) || is_undef(&e) { cur.insert(g, e); continue }
                        let x = self.next; self.next += 1; cur.insert(g, r(x)); self.b[k].d.push(D::Let(x, e));
                    }
                    S::St(a, v, w) => self.b[k].d.push(D::St(a, v, w)),
                    S::No(t) => { self.lost.push(t.clone()); self.b[k].d.push(D::Raw(t)) }
                    _ => {}
                }
            }
            let ret = matches!(self.b[k].end, End::Ret(_));
            end_e(&mut self.b[k].end, &mut |e| { swap(e, &mut |p| match p { E::R(g) if *g < VAL => Some(look(&cur, *g)), _ => None }); if !ret { swap(e, &mut |p| is_undef(p).then_some(E::K(0))) } });
            for t in self.succ(k) { for (i, (g, _)) in phis[t].iter().enumerate() { let v = look(&cur, *g); self.b[t].phi[i].1.push((k, v)) } }
            for c in &kids[k] { work.push((*c, cur.clone())) }
            if self.next > VAL + 300_000 { return Err("this function is too large to decompile".into()) }
        }
        Ok(())
    }
    /// Results of calls that are floats of four bytes.
    fn calls4(&self) -> HashSet<Reg> { self.b.iter().flat_map(|b| &b.d).filter_map(|d| if let D::Call(Some(r), t, _) = d && match t { Tgt::At(a) => self.protos.get(a).is_some_and(|p| p.ret == Ret::F4), Tgt::Name(n) => libc(n).is_some_and(|p| p.0.ret == Ret::F4), _ => false } { Some(*r) } else { None }).collect() }
    /// ARM and Intel keep the other half of a double register when they set one float in it. Where nobody looks at that half, forget it.
    fn upper(&mut self) {
        const UP: u64 = 0xffff_ffff_0000_0000;
        fn part(e: &E) -> Option<&E> { let E::Bi(B::Or, 8, a, b) = e else { return None }; for (x, y) in [(a, b), (b, a)] { if matches!(&**y, E::Bi(B::Shl, 8, _, k) if **k == E::K(32)) || matches!(&**y, E::Bi(B::And, 8, _, k) if **k == E::K(UP)) || **y == E::K(UP) { return Some(x) } } None }
        let defs: HashMap<Reg, (usize, E)> = self.b.iter().enumerate().flat_map(|(k, b)| b.d.iter().filter_map(move |d| if let D::Let(r, e) = d { Some((*r, (k, e.clone()))) } else { None })).collect();
        let phis: HashMap<Reg, Vec<E>> = self.b.iter().flat_map(|b| b.phi.iter().map(|p| (p.0, p.1.iter().map(|x| x.1.clone()).collect()))).collect();
        let calls4 = self.calls4();
        fn single(e: &E, defs: &HashMap<Reg, (usize, E)>, phis: &HashMap<Reg, Vec<E>>, calls: &HashSet<Reg>, n: usize) -> bool { if n > 6 { return false } match e { E::K(v) => *v <= u32::MAX as u64, E::R(x) => calls.contains(x) || defs.get(x).is_some_and(|d| single(&d.1, defs, phis, calls, n + 1)) || phis.get(x).is_some_and(|v| v.iter().all(|e| *e == E::R(*x) || single(e, defs, phis, calls, n + 1))), e => part(e).is_some_and(|x| fwidth(x, defs, 0) == 4 || matches!(x, E::Un(U::Zx, 4, _) | E::K(_))) || fwidth(e, defs, 0) == 4 } }
        for b in &mut self.b { if let End::Ret(Some(E::Name(n, v))) = &mut b.end && n == "ret" { for v in v.iter_mut().skip(1).step_by(2) { if single(v, &defs, &phis, &calls4, 0) { *v = crate::tidy::simp(&un(U::Zx, 4, part(v).unwrap_or(v).clone())) } } } }
        let floats: Vec<Reg> = self.params.iter().filter(|p| p.1 && !self.fwide.contains_key(&p.0)).map(|p| p.0).collect(); let halves = defs.values().any(|d| part(&d.1).is_some());
        if !halves && floats.is_empty() { return }
        let mut need: HashSet<Reg> = HashSet::default();
        fn walk(e: &E, hi: bool, need: &mut HashSet<Reg>) { match e { E::R(v) => if hi { need.insert(*v); } E::Un(_, 4, a) => walk(a, false, need), E::Bi(_, 4, a, b) => { walk(a, false, need); walk(b, false, need) } E::Bi(B::And, 8, a, b) if let E::K(m) = **b => walk(a, hi && m >> 32 != 0, need), E::Bi(B::Or | B::Xor, 8, a, b) => { walk(a, hi, need); walk(b, hi, need) } E::Bi(B::Shl, 8, a, b) if matches!(**b, E::K(k) if k >= 32) => walk(a, false, need), e => e.parts(&mut |p| walk(p, true, need)) } }
        loop {
            let was = need.len();
            for b in &self.b {
                for (v, a) in &b.phi { let hi = need.contains(v); for x in a { walk(&x.1, hi, &mut need) } }
                for d in &b.d { match d { D::Let(v, e) => { let hi = need.contains(v); walk(e, hi, &mut need) } D::St(a, v, w) => { walk(a, true, &mut need); walk(v, *w > 4, &mut need) } d => { let mut d = d.clone(); each_d(&mut d, &mut |e| walk(e, true, &mut need)) } } }
                match &b.end { End::If(e, ..) | End::Switch(e, ..) | End::Lost(e) => walk(e, true, &mut need), End::Ret(Some(E::Name(_, v))) => for e in v { walk(e, true, &mut need) }, End::Ret(Some(e)) => walk(e, true, &mut need), _ => {} }
            }
            if need.len() == was { break }
        }
        // A float parameter of which only four bytes are ever looked at is a small one.
        if !floats.is_empty() { let mut used = HashSet::default(); for b in &mut self.b { for (_, a) in &b.phi { for x in a { regs(&x.1, &mut used) } } for d in &mut b.d { each_d(d, &mut |e| regs(e, &mut used)) } let mut e = b.end.clone(); end_e(&mut e, &mut |e| regs(e, &mut used)) } for v in floats { if used.contains(&v) && !need.contains(&v) { self.fwide.insert(v, 4); } } }
        if !halves { return }
        let mut any = false;
        for b in &mut self.b { for d in &mut b.d { if let D::Let(v, e) = d && !need.contains(v) && let Some(x) = part(e) { let x = x.clone(); *e = un(U::Zx, 4, x); any = true } } }
        if any { crate::tidy::run(self) }
    }
    /// Which parameters are real, and what is returned.
    fn settle(&mut self) {
        if self.e.arch != Arch::Mips { self.upper() }
        let mut used: HashSet<Reg> = HashSet::default();
        for b in &mut self.b { for (_, v) in &b.phi { for (_, e) in v { regs(e, &mut used) } } for d in &mut b.d { each_d(d, &mut |e| regs(e, &mut used)) } let mut e = b.end.clone(); if let End::Ret(Some(E::Name(n, _))) = &e && n == "ret" { e = End::Stop } end_e(&mut e, &mut |e| regs(e, &mut used)) }
        // Of the places a result could be, take the one that was filled on purpose.
        let defs: HashMap<Reg, (usize, E)> = self.b.iter().enumerate().flat_map(|(k, b)| b.d.iter().filter_map(move |d| match d { D::Let(r, e) => Some((*r, (k, e.clone()))), D::Call(Some(r), ..) => Some((*r, (k, E::Name("call".into(), vec![])))), _ => None }).chain(b.phi.iter().map(move |p| (p.0, (k, E::Name("phi".into(), vec![])))))).collect();
        let args: HashSet<Reg> = self.params.iter().map(|x| x.0).collect();
        // A value nothing else uses was worked out to be handed back. A float register only counts if
        // it holds the outcome of float arithmetic, a float function or a float constant.
        let calls4 = self.calls4();
        let phis: HashMap<Reg, Vec<E>> = self.b.iter().flat_map(|b| b.phi.iter().map(|p| (p.0, p.1.iter().map(|x| x.1.clone()).collect()))).collect();
        fn four(e: &E, defs: &HashMap<Reg, (usize, E)>, phis: &HashMap<Reg, Vec<E>>, calls: &HashSet<Reg>, n: usize) -> bool { match e { E::Un(U::SF(4) | U::UF(4) | U::FF(4), ..) | E::Fma(4, _) => true, E::Un(U::FSqrt | U::FNeg | U::FAbs, 4, _) => true, E::Bi(o, 4, ..) => o.float() && !o.test(), E::Un(U::Zx, 4, a) => four(a, defs, phis, calls, n + 1), E::Sel(_, a, b) => four(a, defs, phis, calls, n + 1) || four(b, defs, phis, calls, n + 1), E::R(x) => calls.contains(x) || n < 8 && defs.get(x).is_some_and(|d| four(&d.1, defs, phis, calls, n + 1)) || n < 8 && phis.get(x).is_some_and(|v| v.iter().any(|e| four(e, defs, phis, calls, n + 2))), _ => false } }
        if self.e.arch == Arch::Mips { for b in &mut self.b { if let End::Ret(Some(E::Name(n, v))) = &mut b.end && n == "ret" { if let E::Bi(B::Shl, 8, h, k) = &v[1] && **k == E::K(32) && h.has(&is_undef) { v[1] = E::K(0) } if let E::Bi(B::Or, _, l, h) = &v[1] { if four(l, &defs, &phis, &calls4, 0) { v[1] = (**l).clone() } else if l.has(&is_undef) { v[1] = undef() } else if h.has(&is_undef) { v[1] = crate::tidy::simp(&un(U::Zx, 4, (**l).clone())); if !matches!(v[1], E::K(_)) && fwidth(&v[1], &defs, 0) != 4 { v[1] = un(U::Zx, 4, v[1].clone()) } } } } } }
        if self.ptr() == 4 && self.abi.ret2.is_some() && self.e.pairs.lock().unwrap().contains(&self.f.start) { self.wide = true }
        // The upper half of a sum takes in the carry of the lower one: a result in two registers.
        if self.ptr() == 4 && self.abi.ret2.is_some() && !self.wide {
            fn carries(e: &E, defs: &HashMap<Reg, (usize, E)>, n: usize) -> bool { match e { E::Bi(B::Add | B::Sub, 4, a, b) => [a, b].into_iter().any(|x| { let mut y = &**x; if let E::R(q) = y && let Some(d) = defs.get(q) { y = &d.1 } while let E::Un(U::Zx, _, i) = y { y = i } matches!(y, E::Bi(B::LtU, ..)) || matches!(y, E::Bi(B::Eq, _, _, k) if **k == E::K(0)) }) || n < 8 && (carries(a, defs, n + 1) || carries(b, defs, n + 1)), E::R(q) if n < 8 => defs.get(q).is_some_and(|d| carries(&d.1, defs, n + 1)), E::Un(U::Zx, _, a) => carries(a, defs, n), _ => false } }
            let hi = if self.e.be { 0 } else { 2 };
            self.wide = self.b.iter().any(|b| matches!(&b.end, End::Ret(Some(E::Name(n, v))) if n == "ret" && carries(&v[hi], &defs, 0) && !is_undef(&v[2 - hi])));
        }
        let mut strong = [0; 3]; let mut rets = 0; let mut bad = [false; 3];
        fn floats(e: &E, defs: &HashMap<Reg, (usize, E)>, fcalls: &HashSet<Reg>, phis: &HashMap<Reg, Vec<E>>, n: usize) -> bool { match e { E::R(x) => fcalls.contains(x) || n < 8 && (phis.get(x).is_some_and(|v| v.iter().any(|e| *e != E::R(*x) && floats(e, defs, fcalls, phis, n + 1))) || defs.get(x).is_some_and(|d| floats(&d.1, defs, fcalls, phis, n + 1))), E::Bi(B::Or, 8, a, b) if matches!(&**a, E::Bi(B::Shl | B::And, 8, ..)) || matches!(&**b, E::Bi(B::Shl | B::And, 8, ..)) => [a, b].iter().any(|x| fwidth(x, defs, 0) == 4 && floats(x, defs, fcalls, phis, n + 1)), E::Bi(o, ..) => o.float() && !o.test(), E::Un(U::SF(_) | U::UF(_) | U::FF(_) | U::FSqrt | U::FNeg | U::FAbs | U::FFloor | U::FCeil | U::FTrunc | U::FNear | U::FAway, ..) | E::Fma(..) => true, E::Un(U::Zx, 4, a) => floats(a, defs, fcalls, phis, n + 1), E::Sel(_, a, b) => floats(a, defs, fcalls, phis, n + 1) || floats(b, defs, fcalls, phis, n + 1), E::Ld(a, 4 | 8) => a.known().is_some(), _ => false } }
        let mut fcalls: HashSet<Reg> = HashSet::default(); for b in &self.b { for d in &b.d { if let D::Call(Some(r), t, _) = d && match t { Tgt::Name(n) => libc(n).map(|p| p.0.ret), Tgt::At(a) => self.protos.get(a).map(|p| p.ret), _ => None }.is_some_and(|r| matches!(r, Ret::F4 | Ret::F8)) { fcalls.insert(*r); } } }
        let phis: HashMap<Reg, Vec<E>> = self.b.iter().flat_map(|b| b.phi.iter().map(|p| (p.0, p.1.iter().map(|x| x.1.clone()).collect()))).collect();
        let mut anyfl = false;
        for b in self.b.iter() {
            let End::Ret(Some(E::Name(n, v))) = &b.end else { continue }; if n != "ret" { continue }
            rets += 1;
            anyfl |= floats(&v[1], &defs, &fcalls, &phis, 0);
            for i in 0..3 {
                let unset = |e: &E| is_undef(e) || matches!(e, E::Name(n, _) if n.starts_with("old_"));
                if unset(&v[i]) { bad[i] = true; continue }
                // One way out on which a call has just destroyed it is enough: what the others leave there is not a result either.
                if i == 0 && { let mut w = vec![v[0].clone()]; let mut seen = HashSet::default(); let mut hole = false; while let Some(e) = w.pop() { match &e { E::Name(n, a) if n == "undef" => hole |= !matches!(a.first(), Some(E::K(id)) if self.calls.get(*id as usize).is_none_or(|c| c.1.guess)), E::R(x) if seen.insert(*x) => if let Some(p) = phis.get(x) { w.extend(p.iter().cloned()) }, _ => {} } } hole } { bad[0] = true; continue }
                match &v[i] { E::R(x) if args.contains(x) => { if i != 0 { bad[i] = true } } E::R(x) => if !used.contains(x) { strong[i] += 1 }, _ => strong[i] += 1 }
            }
        }
        // What was put into the register, piece by piece; a half that was left alone is no piece.
        fn pieces(e: &E, o: &mut Vec<E>) { match e { E::Bi(B::Or, 8 | 4, a, b) if [a, b].iter().any(|x| matches!(&***x, E::Bi(B::Shl, 8, _, k) if **k == E::K(32)) || matches!(&***x, E::Bi(B::And, 8, _, k) if **k == E::K(0xffff_ffff_0000_0000))) => { pieces(a, o); pieces(b, o) } E::Bi(B::And, 8, _, k) if **k == E::K(0xffff_ffff_0000_0000) => {} E::Bi(B::Shl, 8, a, k) if **k == E::K(32) => pieces(a, o), E::Un(U::Zx, 4, a) => pieces(a, o), E::K(_) => {} e => o.push(e.clone()) } }
        // The same value in both places: the one it was put into last was meant.
        fn bare(e: &E) -> &E { match e { E::Un(U::Zx, _, a) => bare(a), E::Bi(B::Shr, 8, a, k) if **k == E::K(32) => bare(a), e => e } }
        let after = self.after;
        let shown = |v: &[E], i: usize| { if after && bare(&v[0]) == bare(&v[i]) { return false } let mut p = vec![v[i].clone()]; if v[i].known().is_none() { pieces(&v[i], &mut p) } v[0].has(&|x| p.contains(x)) };
        // A whole number that a conversion left in a float register is on its way somewhere else.
        let whole = |e: &E| -> bool { let mut work = vec![]; pieces(e, &mut work); if work.is_empty() { work.push(e.clone()) } let mut seen: HashSet<Reg> = HashSet::default(); while let Some(e) = work.pop() { match &e { E::Un(U::FS(_) | U::FU(_) | U::FX(_), ..) => return true, E::Un(U::Zx, _, a) => work.push((**a).clone()), E::Sel(_, a, b) => work.extend([(**a).clone(), (**b).clone()]), E::R(x) => if seen.insert(*x) { if let Some(v) = phis.get(x) { work.extend(v.iter().cloned()) } else if let Some(d) = defs.get(x) { let mut p = vec![]; pieces(&d.1, &mut p); work.extend(p) } }, _ => {} } } false };
        // Nor does loading one and doing nothing else with it, unless that is what is handed back. A plain zero is just a cleared register.
        let loaded = self.b.iter().any(|b| matches!(&b.end, End::Ret(Some(E::Name(n, v))) if n == "ret" && matches!(&v[1], E::R(x) if !args.contains(x) && !used.contains(x) && defs.get(x).is_some_and(|d| matches!(d.1, E::Ld(_, 4 | 8))))));
        // Nothing may be left on x86's float stack unless it is the result.
        let x87 = self.e.arch == Arch::X86 && rets > 0 && self.b.iter().all(|b| match &b.end { End::Ret(Some(E::Name(n, v))) if n == "ret" => !is_undef(&v[1]) && !matches!(&v[1], E::Name(n, _) if n.starts_with("old_")), _ => true });
        if !anyfl && !(loaded && strong[0] == 0) && !x87 { bad[1] = true }
        if self.b.iter().any(|b| matches!(&b.end, End::Ret(Some(E::Name(n, v))) if n == "ret" && whole(&v[1]))) { bad[1] = true }
        // Destroyed by a call on the way, so it cannot be the result.
        let gone = |e: &E| -> bool { let mut work = vec![e.clone()]; let mut seen: HashSet<Reg> = HashSet::default(); while let Some(e) = work.pop() { let mut hit = false; fn seek(e: &E, f: &mut dyn FnMut(&E)) { f(e); e.parts(&mut |p| seek(p, f)) } let mut next = vec![]; seek(&e, &mut |p| match p { E::Name(n, v) if n == "undef" => { hit |= match v.first() { Some(E::K(i)) => match self.calls.get(*i as usize) { Some((Tgt::At(_), p)) => !p.guess, Some((Tgt::Name(n), _)) => libc(n).is_some(), _ => false }, _ => true } } E::R(x) => if seen.insert(*x) && let Some(v) = phis.get(x) { next.extend(v.iter().cloned()) }, _ => {} }); if hit { return true } work.extend(next) } false };
        fn moved(e: &E) -> bool { match e { E::R(_) | E::K(_) => true, E::Un(U::Zx, _, a) => moved(a), E::Bi(B::Or | B::Shl | B::Shr | B::And, _, a, b) => moved(a) && moved(b), _ => false } }
        // Read somewhere other than on the way to being handed back?
        let mut direct: HashSet<Reg> = HashSet::default(); for b in &mut self.b { for d in &mut b.d { each_d(d, &mut |e| regs(e, &mut direct)) } let mut e = b.end.clone(); if !matches!(&e, End::Ret(Some(E::Name(n, _))) if n == "ret") { end_e(&mut e, &mut |e| regs(e, &mut direct)) } }
        let elsewhere = |e: &E| -> bool { let mut u = HashSet::default(); regs(e, &mut u); let mut work: Vec<Reg> = u.iter().copied().collect(); while let Some(x) = work.pop() { if args.contains(&x) || direct.contains(&x) { return true } if let Some(v) = phis.get(&x) { for e in v { let mut n = HashSet::default(); regs(e, &mut n); for y in n { if u.insert(y) { work.push(y) } } } } } false };
        // Compilers also hand floats back in xmm0 between a file's own functions.
        let sse = self.e.arch == Arch::X86 && rets > 0 && !x87 && { let mut any = false; let all = self.b.iter().all(|b| match &b.end { End::Ret(Some(E::Name(n, v))) if n == "ret" => { let e = &v[3]; let own = !is_undef(e) && !shown(v, 3) && !gone(e) && !whole(e) && !matches!(e, E::Name(..)) && !(moved(e) && elsewhere(e)); let made = own && floats(e, &defs, &fcalls, &phis, 0) && !matches!(e, E::Ld(..)); any |= made; made || own && matches!(e, E::K(_) | E::Ld(..)) || own && matches!(e, E::R(x) if defs.get(x).is_some_and(|d| matches!(d.1, E::K(_) | E::Ld(_, 4 | 8)))) } _ => true }); all && any };
        let at = if sse { 3 } else { 1 };
        // Compilers drop float arithmetic nobody reads. A float worked out and then left in the result register is the result,
        // whatever happens to be in the other one.
        // Worked out some other way, on every path, and put there for nobody else to read.
        let set = |e: &E| -> bool { let mut u = HashSet::default(); regs(e, &mut u); let mut work: Vec<E> = vec![e.clone()]; let mut seen: HashSet<Reg> = HashSet::default(); let mut real = false; while let Some(e) = work.pop() { if e.has(&|p| matches!(p, E::Name(n, _) if n == "undef" || n.starts_with("old_"))) { return false } match &e { E::R(x) => if seen.insert(*x) { if let Some(v) = phis.get(x) { work.extend(v.iter().cloned()) } else if defs.get(x).is_some_and(|d| matches!(d.1, E::K(_))) {} else if !defs.get(x).is_some_and(|d| !matches!(d.1, E::Name(..)) || fcalls.contains(x)) { return false } else { real = true } } E::K(_) => {} _ => real = true } } real };
        let made = { let (mut any, mut all) = (false, rets > 0); for b in &self.b { if let End::Ret(Some(E::Name(n, v))) = &b.end && n == "ret" { let e = &v[1]; // A whole number that came back from a call and was copied over is there for the caller.
            let copied = moved(e) && !matches!(e, E::K(_)) && { let mut u = HashSet::default(); regs(e, &mut u); !u.is_empty() && u.iter().all(|x| !fcalls.contains(x) && defs.get(x).is_some_and(|d| matches!(&d.1, E::Name(n, _) if n == "call"))) };
            let mine = copied || !(moved(e) && elsewhere(e)) && !shown(v, 1) && !gone(e) && !whole(e); if mine && !matches!(e, E::K(_) | E::Ld(..)) && !is_undef(e) && (copied || floats(e, &defs, &fcalls, &phis, 0) || set(e)) { any = true } else if !(matches!(e, E::K(_)) || mine && matches!(e, E::R(x) if defs.get(x).is_some_and(|d| matches!(d.1, E::K(_) | E::Ld(_, 4 | 8))))) { all = false } } } all && (any || self.zeroed.is_some() && (bad[0] || strong[0] == 0)) };
        let fl = |d: &Dec, w: u8| { let _ = d; if w == 4 { Ret::F4 } else { Ret::F8 } };
        let mut ret = if rets == 0 { Ret::None } else if x87 { Ret::F8 } else if sse || made || !bad[1] && (bad[0] || strong[0] == 0 && strong[1] > 0) { let w = self.b.iter().find_map(|b| if let End::Ret(Some(E::Name(_, v))) = &b.end { match &v[at] { E::K(_) => None, E::R(x) if calls4.contains(x) => Some(4), E::R(x) => defs.get(x).map(|d| fwidth(&d.1, &defs, 0)), e => Some(fwidth(e, &defs, 0)) } } else { None }).unwrap_or(if self.zeroed == Some(4) { 4 } else { 8 }); fl(self, w) } else if bad[0] { Ret::None } else { Ret::Int };
        // A function that leaves its first argument in the result register by accident returns nothing.
        if ret == Ret::Int && self.abi.ret == self.abi.gp.first().copied().unwrap_or(99) && self.b.iter().all(|b| match &b.end { End::Ret(Some(E::Name(_, v))) => v[0] == r(self.params[0].0), _ => true }) && !self.b.iter().any(|b| b.d.iter().any(|d| matches!(d, D::Call(..)))) && self.b.iter().any(|b| b.d.iter().any(|d| matches!(d, D::St(..)))) { ret = Ret::None }
        let pair = self.e.pairs.lock().unwrap().contains(&self.f.start); 
        // A call on the way that gives four bytes leaves nothing sensible in the other half.
        let wide = self.wide && ret == Ret::Int && !bad[2] && (pair || !self.b.iter().any(|b| matches!(&b.end, End::Ret(Some(E::Name(n, v))) if n == "ret" && gone(&v[2]))));
        if wide { let (lo, hi) = if self.e.be { (2, 0) } else { (0, 2) }; for b in &mut self.b { if let End::Ret(Some(E::Name(n, v))) = &mut b.end && n == "ret" { v[0] = bi(B::Or, 8, un(U::Zx, 4, v[lo].clone()), bi(B::Shl, 8, un(U::Zx, 4, v[hi].clone()), k(32))) } } }
        let i = match ret { Ret::None => 9, Ret::F4 | Ret::F8 => at, _ => 0 };
        for b in &mut self.b { if let End::Ret(x) = &mut b.end { if let Some(E::Name(n, v)) = x.clone() && n == "ret" { *x = v.get(i).cloned() } } }
        let mut used: HashSet<Reg> = HashSet::default();
        crate::tidy::run(self);
        // Values no path ever sets.
        { let mut dead: HashSet<Reg> = self.b.iter().flat_map(|b| b.phi.iter().map(|p| p.0)).collect(); loop { let n = dead.len(); for b in &self.b { for (v, a) in &b.phi { if a.iter().any(|x| !is_undef(&x.1) && !matches!(&x.1, E::R(q) if dead.contains(q))) { dead.remove(v); } } } if dead.len() == n { break } }
          let mut set: HashSet<Reg> = self.params.iter().map(|p| p.0).collect(); set.insert(SP0); for b in &self.b { for d in &b.d { if let D::Let(v, _) | D::Call(Some(v), ..) = d { set.insert(*v); } } for p in &b.phi { if !dead.contains(&p.0) { set.insert(p.0); } } }
          for b in &mut self.b { b.phi.retain(|p| !dead.contains(&p.0)); let mut f = |e: &mut E| swap(e, &mut |p| if let E::R(q) = p && !set.contains(q) { Some(undef()) } else { None }); for (_, a) in &mut b.phi { for x in a { f(&mut x.1) } } for d in &mut b.d { each_d(d, &mut f) } end_e(&mut b.end, &mut f) } }
        for b in &mut self.b { for (_, v) in &b.phi { for (_, e) in v { regs(e, &mut used) } } for d in &mut b.d { each_d(d, &mut |e| regs(e, &mut used)) } let mut e = b.end.clone(); end_e(&mut e, &mut |e| regs(e, &mut used)) }
        let nf = self.params.iter().filter(|p| p.1).count(); let ni = self.params.len() - nf;
        let last = |v: &[(Reg, bool)]| v.iter().rposition(|x| used.contains(&x.0)).map_or(0, |i| i + 1);
        let odd = self.stray(self.odd, self.lone); let (oi, of) = (odd.iter().filter(|x| !x.1).count(), odd.iter().filter(|x| x.1).count());
        // Those that turned out not to matter are left out.
        let (a, b, c, d) = (ni - oi, ni, self.params.len() - of, self.params.len()); let need = if self.mix == 0 || self.e.arch == Arch::Mips { 0 } else { (7 - self.mix.leading_zeros() as usize) + 1 - self.mix.count_ones() as usize }; let mut p: Vec<(Reg, bool)> = self.params[..last(&self.params[..a]).max(need.min(a))].to_vec(); let mut mask = 0u64;
        let mut keep = |p: &mut Vec<(Reg, bool)>, v: &[(Reg, bool)], fl: bool| for (x, o) in v.iter().zip(odd.iter().filter(|x| x.1 == fl)) { if used.contains(&x.0) { p.push(*x); mask |= if o.2 { 3 } else { 1 } << o.0 } };
        keep(&mut p, &self.params[a..b], false); let ints = p.len(); p.extend(&self.params[b..b + if self.abi.win { c - b } else { last(&self.params[b..c]) }]); keep(&mut p, &self.params[c..d], true); let floats = p.len() - ints; self.odd = mask;
        self.params = p;
        // Something a call left in a register, used as if it were a result: say so instead of making it up.
        { let mut left: BTreeSet<(u64, u64)> = BTreeSet::new(); fn seek(e: &E, o: &mut BTreeSet<(u64, u64)>) { if let E::Name(n, v) = e && n == "undef" && let [E::K(i), rest @ ..] = &v[..] { o.insert((*i, rest.first().and_then(|e| e.known()).unwrap_or(u64::MAX))); } e.parts(&mut |p| seek(p, o)) }
          for b in &mut self.b { for d in &mut b.d { if let D::Call(_, t, v) = d { for e in v { if !is_undef(e) { seek(e, &mut left) } else if self.e.arch.ptr() == 4 && !matches!(t, Tgt::At(a) if self.protos.get(a).is_some_and(|p| p.guess)) { let mut o = BTreeSet::new(); seek(e, &mut o); left.extend(o.into_iter().filter(|x| self.abi.ret2.map(|r| r as u64) == Some(x.1) && matches!(self.calls.get(x.0 as usize), Some((Tgt::At(_), p)) if !p.wide))) } } continue } each_d(d, &mut |e| seek(e, &mut left)) } if let End::If(e, ..) | End::Switch(e, ..) = &b.end { seek(e, &mut left) } if let End::Ret(Some(e)) = &b.end && !is_undef(e) { seek(e, &mut left) } }
          let mut said = BTreeSet::new(); for (i, q) in left { if self.ptr() == 4 && self.abi.ret2.map(|r| r as u64) == Some(q) && let Some((Tgt::At(a), p)) = self.calls.get(i as usize) && !p.wide { let a = if self.e.arch == Arch::Arm { a & !1 } else { *a }; if self.e.pairs.lock().unwrap().insert(a) { self.learned = true; self.e.known.lock().unwrap().remove(&a); self.e.seen.lock().unwrap().clear(); continue } } if !said.insert(i) { continue } let n = match self.calls.get(i as usize).map(|c| c.0.clone()) { Some(Tgt::Name(n)) => n, Some(Tgt::At(a)) => format!("sub_{a:x}"), _ => "a function pointer".into() }; self.lost.push(format!("a second value {n} leaves in a register")) } }
        let ptrs = { let z = self.ptr(); let mut o: HashSet<Reg> = HashSet::default();
            fn base(e: &E, z: u8, o: &mut HashSet<Reg>) { match e { E::R(q) => { o.insert(*q); } E::Bi(B::Add, w, a, b) if *w == z => { if matches!(**b, E::K(_) | E::Bi(..) | E::Un(..)) { base(a, z, o) } else if matches!(**a, E::Bi(..) | E::Un(..)) { base(b, z, o) } } _ => {} } }
            fn seek(e: &E, z: u8, o: &mut HashSet<Reg>) { if let E::Ld(a, _) = e { base(a, z, o) } e.parts(&mut |p| seek(p, z, o)) }
            let mut calls: Vec<(Tgt, Vec<E>)> = vec![];
            for b in &mut self.b { for d in &mut b.d { if let D::St(a, ..) = d { base(a, z, &mut o) } if let D::Call(_, t, v) = d { calls.push((t.clone(), v.clone())) } each_d(d, &mut |e| seek(e, z, &mut o)) } end_e(&mut b.end, &mut |e| seek(e, z, &mut o)) }
            for (t, v) in calls { let m = match &t { Tgt::Name(n) => libc_text(n).map_or(0, |s| s[1..].chars().filter(|c| *c != '.' && *c != 'd' && *c != 'f').enumerate().fold(0u32, |m, (i, c)| if c == 'p' { m | 1 << i.min(31) } else { m })), Tgt::At(a) if *a != self.f.start => self.proto_of(*a).ptrs, _ => 0 }; for (i, e) in v.iter().enumerate().take(32) { if m >> i & 1 != 0 && let E::R(q) = e { o.insert(*q); } } }
            for _ in 0..4 { for b in &self.b { for (v, a) in &b.phi { if o.contains(v) { for (_, x) in a { if let E::R(q) = x { o.insert(*q); } } } } for d in &b.d { if let D::Let(v, e) = d && o.contains(v) { base(e, z, &mut o) } } } }
            self.params.iter().take(ints.min(32)).enumerate().fold(0u32, |m, (i, p)| if o.contains(&p.0) { m | 1 << i } else { m }) };
        let short = self.params[ints..].iter().enumerate().fold(0u32, |n, (i, p)| n | ((self.fwide.get(&p.0) == Some(&4)) as u32) << i.min(31));
        if self.e.arch == Arch::Mips { let n = floats - (self.odd >> 32 != 0) as usize * self.stray(self.odd, self.lone).iter().filter(|x| x.1).count(); self.mix = [0, 1, 3][n.min(2)]; }
        let holes = self.params[..ints.min(32)].iter().enumerate().filter(|(_, p)| !used.contains(&p.0)).fold(0, |m, (i, _)| m | 1 << i);
        self.proto = Proto { holes, lone: self.lone, guess: false, odd: self.odd, mix: self.mix, short, ptrs, ints, floats, ret, vararg: None, regs: self.quick, sse: sse && matches!(ret, Ret::F4 | Ret::F8), pops: self.proto.pops, eights: self.params[..ints].iter().enumerate().filter(|(i, p)| *i < 32 && self.wides.contains(&p.0)).fold(0, |n, (i, _)| n | 1 << i), wide };
    }
}
/// Which arguments the checking versions of library calls (`__sprintf_chk`) have on top of the plain ones.
fn fortified(t: &Tgt) -> &'static [usize] { if let Tgt::Name(n) = t { match n.as_str() { "__printf_chk" => &[0usize][..], "__fprintf_chk" | "__vfprintf_chk" | "__asprintf_chk" | "__vasprintf_chk" | "__dprintf_chk" | "__fgets_chk" | "__fread_chk" => &[1], "__vprintf_chk" => &[0], "__sprintf_chk" | "__vsprintf_chk" => &[1, 2], "__snprintf_chk" | "__vsnprintf_chk" => &[2, 3], "__memcpy_chk" | "__memmove_chk" | "__memset_chk" | "__mempcpy_chk" | "__strncpy_chk" | "__stpncpy_chk" | "__strncat_chk" | "__read_chk" => &[3], "__strcpy_chk" | "__strcat_chk" | "__stpcpy_chk" | "__realpath_chk" | "__getcwd_chk" => &[2], "__longjmp_chk" => &[9], _ => &[] } } else { &[] } }
fn unfortify(t: &mut Tgt) { if let Tgt::Name(n) = t { *n = n.trim_start_matches('_').trim_end_matches("_chk").to_string() } }
/// Does this vector operation look at what its destination held?
fn reads_old(o: &Vo) -> bool { use Vf::*; o.imm >> 63 != 0 || matches!(o.op, Bsl | Bit | Bif | Mla | Mls | Aba(_) | AdaLP(_) | AbaL(_) | MlaL(_) | MlsL(_) | SraI(_) | RSraI(_) | Sri | Sli | Ins(_) | InsG(_) | Tbx(_) | FMla | FMls) }
/// Vector operations that only move bits, or work on 64-bit pieces, said without a helper.
fn plain_vector(o: &Vo, a: &[E; 2], b: &[E; 2], c: &[E; 2]) -> Option<(E, E)> {
    use Vf::*;
    let w = o.w; let n = o.n as usize; let per = 8 / w as usize; let bits = w as u64 * 8; let all = n / w as usize;
    let lane = |v: &[E; 2], i: usize, w: u8| -> E { let k = i * w as usize; let x = v[k / 8].clone(); if w == 8 { x } else { un(U::Zx, w, bi(B::Shr, 8, x, E::K((k % 8) as u64 * 8))) } };
    let build = |f: &dyn Fn(usize) -> E, w: u8| -> (E, E) { let per = 8 / w as usize; let half = |h: usize| { let mut e: Option<E> = None; for i in 0..per { if (h * per + i) * w as usize >= n.max(8) { break } let x = f(h * per + i); let x = if i == 0 { x } else { bi(B::Shl, 8, x, E::K(i as u64 * w as u64 * 8)) }; e = Some(match e { None => x, Some(y) => bi(B::Or, 8, y, x) }) } e.unwrap_or(E::K(0)) }; (half(0), half(1)) };
    let both = |f: &dyn Fn(usize) -> E| (f(0), f(1));
    let two = |op: B| both(&|h| bi(op, 8, a[h].clone(), b[h].clone()));
    let inv = |e: &E| un(U::Not, 8, e.clone());
    Some(match o.op {
        And => two(B::And), Or if a == b => (a[0].clone(), a[1].clone()), Or => two(B::Or), Eor => two(B::Xor), Bic => both(&|h| bi(B::And, 8, a[h].clone(), inv(&b[h]))), Orn => both(&|h| bi(B::Or, 8, a[h].clone(), inv(&b[h]))), Not => both(&|h| inv(&a[h])),
        Add if w == 8 => two(B::Add), Sub if w == 8 => two(B::Sub), Neg if w == 8 => both(&|h| un(U::Neg, 8, a[h].clone())),
        ShlI if w == 8 && o.imm < 64 => both(&|h| bi(B::Shl, 8, a[h].clone(), E::K(o.imm))), ShrI(s) if w == 8 && o.imm & 255 < 64 => both(&|h| bi(if s { B::Sar } else { B::Shr }, 8, a[h].clone(), E::K(o.imm & 255))),
        FAdd if w == 8 => two(B::FAdd), FSub if w == 8 => two(B::FSub), FMul if w == 8 => two(B::FMul), FDiv if w == 8 => two(B::FDiv), FNeg if w == 8 => both(&|h| un(U::FNeg, 8, a[h].clone())), FAbs if w == 8 => both(&|h| un(U::FAbs, 8, a[h].clone())), FSqrt if w == 8 => both(&|h| un(U::FSqrt, 8, a[h].clone())),
        CvtSF if w == 8 => both(&|h| un(U::SF(8), 8, a[h].clone())), CvtUF if w == 8 => both(&|h| un(U::UF(8), 8, a[h].clone())), CvtFS if w == 8 => both(&|h| un(U::FS(8), 8, a[h].clone())), CvtFU if w == 8 => both(&|h| un(U::FU(8), 8, a[h].clone())),
        AddP if w == 8 && n == 8 => (bi(B::Add, 8, a[0].clone(), a[1].clone()), E::K(0)), AddP if w == 8 => (bi(B::Add, 8, a[0].clone(), a[1].clone()), bi(B::Add, 8, b[0].clone(), b[1].clone())),
        Dup | DupG => { let x = if o.op == Dup { lane(a, o.imm as usize & (16 / w as usize - 1), w) } else { un(U::Zx, w, a[0].clone()) }; let x = if w == 8 { x } else if matches!(x, E::K(_)) || w == 4 { let y = x.clone(); if w == 4 { bi(B::Or, 8, x, bi(B::Shl, 8, y, E::K(32))) } else { bi(B::Mul, 8, x, E::K(u64::MAX / mask(w))) } } else { bi(B::Mul, 8, x, E::K(u64::MAX / mask(w))) }; (x.clone(), x) }
        Ins(d) | InsG(d) => { let x = if matches!(o.op, Ins(_)) { lane(a, o.imm as usize & (16 / w as usize - 1), w) } else { un(U::Zx, w, a[0].clone()) }; let (h, s) = (d as usize / per, (d as usize % per) as u64 * bits); let v = if w == 8 { x } else { bi(B::Or, 8, bi(B::And, 8, c[h].clone(), E::K(!(mask(w) << s))), bi(B::Shl, 8, x, E::K(s))) }; if h == 0 { (v, c[1].clone()) } else { (c[0].clone(), v) } }
        Ext => { let t: Vec<&E> = if n == 16 { vec![&a[0], &a[1], &b[0], &b[1]] } else { vec![&a[0], &b[0]] }; let at = |byte: u64| { let (i, s) = ((byte / 8) as usize, byte % 8 * 8); let x = t.get(i).map_or(E::K(0), |x| (*x).clone()); if s == 0 { x } else { bi(B::Or, 8, bi(B::Shr, 8, x, E::K(s)), bi(B::Shl, 8, t.get(i + 1).map_or(E::K(0), |x| (*x).clone()), E::K(64 - s))) } }; (at(o.imm), if n == 16 { at(o.imm + 8) } else { E::K(0) }) }
        Zip1 | Zip2 if w >= 4 && all > 1 => { let k = if o.op == Zip2 { all / 2 } else { 0 }; build(&|j| lane(if j % 2 == 1 { b } else { a }, j / 2 + k, w), w) }
        Uzp1 | Uzp2 if w >= 4 && all > 1 => { let k = (o.op == Uzp2) as usize; build(&|j| if j < all / 2 { lane(a, j * 2 + k, w) } else { lane(b, (j - all / 2) * 2 + k, w) }, w) }
        Trn1 | Trn2 if w >= 4 && all > 1 => { let k = (o.op == Trn2) as usize; build(&|j| if j % 2 == 1 { lane(b, j - 1 + k, w) } else { lane(a, j + k, w) }, w) }
        Xtn if w == 4 && o.imm >> 63 == 0 => (bi(B::Or, 8, lane(a, 0, 8).clone().zx4(), bi(B::Shl, 8, a[1].clone(), E::K(32))), E::K(0)),
        ShllI(s) if w == 4 => { let k = if o.imm >> 63 != 0 { 2 } else { 0 }; let sh = o.imm & 255; both(&|h| { let x = lane(a, h + k, 4); let x = if s { un(U::Sx, 4, x) } else { x }; if sh == 0 { x } else { bi(B::Shl, 8, x, E::K(sh)) } }) }
        _ => return None,
    })
}
/// How wide a float this value is.
fn fwidth(e: &E, defs: &HashMap<Reg, (usize, E)>, n: usize) -> u8 { match e { E::Bi(o, w, ..) if o.float() => *w, E::Bi(o, 4, ..) if !o.test() => 4, E::Un(U::SF(w) | U::UF(w) | U::FF(w), ..) => *w, E::Un(U::FSqrt | U::FAbs | U::FNeg | U::FFloor | U::FCeil | U::FTrunc | U::FNear | U::FAway, w, _) => *w, E::Fma(w, _) => *w, E::Ld(_, w) => *w, E::Un(U::Zx, w, _) if *w == 4 => 4, E::R(x) if n < 6 => defs.get(x).map_or(8, |d| fwidth(&d.1, defs, n + 1)), E::Sel(_, a, _) => fwidth(a, defs, n + 1), _ => 8 } }
fn note(ip: u64) -> Reg { 9_000_000 + (ip % 900_007) as Reg }
/// Step back over one statement: rewrite the expressions in terms of what came before it.
fn back(v: &mut [(E, bool)], s: &S) -> Option<()> {
    match s {
        S::Set(g, x) => { if let E::Name(n, _) = x && (n.starts_with("call#") || n == "undef") && v.iter().any(|e| e.0.has(&|p| *p == E::R(*g))) { return None } for e in v { swap(&mut e.0, &mut |p| if *p == E::R(*g) { Some(x.clone()) } else { None }) } }
        S::Fl(s, f) => for e in v { swap(&mut e.0, &mut |p| if let E::Cc(c, q) = p && q == s { Some(E::Of(*c, f.clone())) } else { None }) },
        S::St(a, x, w) => for e in v { swap(&mut e.0, &mut |p| if let E::Ld(b, n) = p && n <= w && **b == *a { Some(un(U::Zx, *n, x.clone())) } else { None }) },
        S::Call(_) => return None,
        _ => {}
    }
    Some(())
}
pub fn regs(e: &E, o: &mut HashSet<Reg>) { if let E::R(g) = e { o.insert(*g); } if let E::Cc(_, s) = e { o.insert(CODES + *s as Reg); } e.parts(&mut |p| regs(p, o)) }
fn vec_regs(s: &S, o: &mut HashSet<Reg>) { if let S::Vec(v) = s { for n in [v.a, v.b, v.d] { if n < 32 { o.insert(FP + n); o.insert(FP + HI + n); } } } }
pub fn each_d(d: &mut D, f: &mut dyn FnMut(&mut E)) { match d { D::Let(_, e) => f(e), D::St(a, v, _) => { f(a); f(v) } D::Call(_, t, v) => { if let Tgt::Ptr(e) = t { f(e) } for e in v { f(e) } } D::Raw(_) => {} } }
pub fn each_end(e: &mut End, f: &mut dyn FnMut(&mut E)) { end_e(e, f) }
#[test]
fn plain_vectors_agree() {
    use Vf::*;
    let mut z = 0x9e37_79b9_7f4a_7c15u64; let mut rnd = || { z ^= z << 13; z ^= z >> 7; z ^= z << 17; z };
    let mut bad: BTreeSet<String> = BTreeSet::new(); let mut n_ok = 0;
    for op in [And, Or, Eor, Bic, Orn, Not, Add, Sub, Neg, ShlI, ShrI(true), ShrI(false), AddP, Dup, DupG, Ins(0), Ins(1), Ins(5), InsG(0), InsG(1), Ext, Zip1, Zip2, Uzp1, Uzp2, Trn1, Trn2, Xtn, ShllI(true), ShllI(false)] { for w in [1u8, 2, 4, 8] { for n in [8u8, 16] { for imm in 0..16u64 {
        if let Ins(d) | InsG(d) = op && d as usize * w as usize >= 16 { continue } if op == Ext && (w != 1 || imm >= n as u64) || matches!(op, Dup | Ins(_)) && imm * w as u64 >= 16 || matches!(op, Xtn | ShllI(_)) && w == 8 { continue }
        for top in [false, true] { if top && !matches!(op, Xtn | ShllI(_)) { continue } let v = Vo { op, w, n: if matches!(op, Xtn) { 8 } else { n }, d: 2, a: 0, b: 1, imm: imm | (top as u64) << 63 };
        let six: Vec<u64> = (0..6).map(|_| rnd()).collect(); let e = |i: usize| [E::K(six[i]), E::K(six[i + 1])]; let j = |i: usize| six[i] as u128 | (six[i + 1] as u128) << 64;
        if n == 8 && matches!(op, ShllI(_)) { continue }
        let m = if n == 8 && !matches!(op, Dup | Ins(_) | InsG(_) | Xtn | AddP) { u64::MAX as u128 } else { u128::MAX };
        let Some((lo, hi)) = plain_vector(&v, &e(0), &e(2), &e(4)) else { continue }; let Some(want) = crate::ir::vec(&v, j(0) & m, j(2) & m, j(4)) else { continue };
        let got = (crate::tidy::simp(&lo).known(), if v.n <= 8 { Some(0) } else { crate::tidy::simp(&hi).known() });
        if got != (Some(want as u64), Some(if v.n <= 8 { 0 } else { (want >> 64) as u64 })) { bad.insert(format!("{op:?} w{w} n{n} imm{imm} {top}: {got:x?} want {want:x}")); } else { n_ok += 1 }
    } } } } }
    for b in bad.iter().take(40) { println!("BAD {b}") } println!("ok {n_ok}"); assert!(bad.is_empty());
}
