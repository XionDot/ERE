//! Hand the spec to an LLM, build and test what it writes, and send the failures back until it
//! passes. The model is any command that reads a prompt on stdin and prints a solution, or any service
//! that speaks the OpenAI chat format, so ERE is tied to no provider.
use crate::{elf::Elf, spec::{self, Sig}};
use serde_json::{Value, json};
use std::{fmt::Write as _, fs, path::PathBuf, process::Command, time::Duration};

/// Where the key for a model's service is kept. The programs a model writes are run without it.
const KEY: &str = "SQETCH_API_KEY";

/// How each language is built and run. `{src}` is the source file, `{out}` the compiled program.
struct Lang { name: &'static str, ext: &'static str, build: &'static [&'static str], run: &'static [&'static str] }
const LANGS: &[Lang] = &[
    Lang { name: "c", ext: "c", build: &["cc", "-O2", "-w", "-o", "{out}", "{src}", "-lm"], run: &["{out}"] },
    Lang { name: "rust", ext: "rs", build: &["rustc", "-O", "-o", "{out}", "{src}"], run: &["{out}"] },
    Lang { name: "go", ext: "go", build: &["go", "build", "-o", "{out}", "{src}"], run: &["{out}"] },
    Lang { name: "cpp", ext: "cpp", build: &["c++", "-O2", "-w", "-o", "{out}", "{src}"], run: &["{out}"] },
    Lang { name: "zig", ext: "zig", build: &["zig", "build-exe", "-OReleaseFast", "-femit-bin={out}", "{src}"], run: &["{out}"] },
    Lang { name: "python", ext: "py", build: &[], run: &["python3", "{src}"] },
    Lang { name: "javascript", ext: "js", build: &[], run: &["node", "{src}"] },
    Lang { name: "ruby", ext: "rb", build: &[], run: &["ruby", "{src}"] },
    Lang { name: "php", ext: "php", build: &[], run: &["php", "{src}"] },
    Lang { name: "perl", ext: "pl", build: &[], run: &["perl", "{src}"] },
];
fn lang(name: &str) -> Option<&'static Lang> {
    let n = name.to_lowercase();
    let n = match n.as_str() { "js" | "node" => "javascript", "py" => "python", "c++" | "cxx" => "cpp", "rs" => "rust", "golang" => "go", x => x };
    LANGS.iter().find(|l| l.name == n)
}

/// Pull the program out of a model's reply: the first fenced code block, else the whole text.
fn extract(reply: &str) -> (Option<String>, String) {
    let mut lang = None;
    if let Some(a) = reply.find("```") {
        let after = &reply[a + 3..];
        let nl = after.find('\n').unwrap_or(0);
        let tag = after[..nl].trim();
        if !tag.is_empty() && tag.chars().all(|c| c.is_ascii_alphanumeric() || c == '+' || c == '#') { lang = Some(tag.to_string()) }
        if let Some(end) = after[nl..].find("```") { return (lang, after[nl..][..end].trim_matches('\n').to_string()) }
    }
    (lang, reply.to_string())
}

fn prompt(e: &Elf, who: &str, sig: &Sig, spec: &spec::Spec, lang: &str, round: usize, feedback: &str) -> String {
    let mut p = String::new();
    if round == 0 {
        let _ = write!(p, "Reimplement one function in {lang}, from its behaviour alone. You cannot see its source.\n\nThe function's shape is `{}`.\n\n{}\n", sig.text, sig.protocol());
        p.push_str("\nWrite a complete, self-contained program that reads standard input and writes standard output exactly as described. Read every line until input ends. Put the program in one fenced code block and nothing that must be installed beyond the language's standard library.\n");
        let dis = crate::show_text(e, who, 80).unwrap_or_default();
        if !dis.is_empty() { let _ = write!(p, "\nFor reference, the original machine code (you do not have to follow it, only match its behaviour):\n{}\n", dis); }
        p.push_str("\nSome examples of input and the exact output expected (TAB shown as \\t):\n");
        for c in spec.cases.iter().take(12) { let _ = writeln!(p, "{}  =>  {}", spec::line(sig, c).replace('\t', "\\t"), c.want.iter().map(|w| w.show()).collect::<Vec<_>>().join("\\t")); }
    } else {
        let _ = write!(p, "That program is not correct yet. Here is how it did against the original, on new inputs:\n\n{feedback}\n\nFix the program and send the complete corrected {lang} program in one fenced code block.");
    }
    p
}

#[allow(dead_code)]
pub struct Driven { pub passed: bool, pub lang: String, pub source: String, pub path: PathBuf, pub rounds: usize, pub log: String }

pub fn rewrite(e: &Elf, who: &str, sig: Sig, want_lang: Option<&str>, model: &str, rounds: usize, seed: u64, out_dir: &str, tol: f64) -> Result<Driven, String> {
    let f = crate::find_func(e, who)?;
    let mut log = String::new();
    let mut last_src = String::new();
    let mut lang_name = want_lang.unwrap_or("c").to_string();
    let mut history = String::new();
    let mut talk: Vec<Value> = vec![];
    for round in 0..rounds.max(1) {
        // A fresh spec each round, so the model is tested on cases it has not seen.
        let sp = spec::make(e, f, sig.clone(), 600, seed + round as u64 * 7919, Duration::from_secs(6))?;
        if sp.cases.is_empty() { return Err(format!("{}no usable cases: check the signature", sp.summary())); }
        let p = prompt(e, who, &sig, &sp, &lang_name, round, &history);
        let reply = if model.starts_with("https://") || model.starts_with("http://") {
            talk.push(json!({ "role": "user", "content": p }));
            let r = ask_api(model, &talk)?;
            talk.push(json!({ "role": "assistant", "content": r }));
            r
        } else { ask(&crate::shell(model), &p)? };
        let (tag, code) = extract(&reply);
        if round == 0 && want_lang.is_none() { if let Some(t) = tag.as_deref().and_then(lang) { lang_name = t.name.into() } }
        let l = lang(&lang_name).ok_or_else(|| format!("no runner for language {lang_name}; known: {}", LANGS.iter().map(|l| l.name).collect::<Vec<_>>().join(", ")))?;
        last_src = code.clone();
        let dir = PathBuf::from(out_dir);
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let src = dir.join(format!("{who}.{}", l.ext));
        fs::write(&src, &code).map_err(|e| e.to_string())?;
        let out = dir.join(who);
        let fill = |a: &[&str]| -> Vec<String> { a.iter().map(|x| x.replace("{src}", src.to_str().unwrap()).replace("{out}", out.to_str().unwrap())).collect() };
        let _ = writeln!(log, "round {} — {lang_name}, {} lines", round + 1, code.lines().count());
        if !l.build.is_empty() {
            let b = fill(l.build);
            let r = Command::new(&b[0]).args(&b[1..]).env_remove(KEY).output().map_err(|e| format!("could not run the {lang_name} compiler ({}): {e}", b[0]))?;
            if !r.status.success() {
                let msg = String::from_utf8_lossy(&r.stderr);
                let _ = writeln!(log, "  did not compile");
                history = format!("It does not compile:\n{}", tail(&msg, 30));
                if round + 1 == rounds { return Ok(Driven { passed: false, lang: lang_name, source: last_src, path: src, rounds: round + 1, log }); }
                continue;
            }
        }
        let cmd = fill(l.run);
        let v = spec::judge(&sig, &sp, Command::new(&cmd[0]).args(&cmd[1..]).env_remove(KEY), tol, Duration::from_secs(120))?;
        if v.failed.is_empty() {
            let _ = writeln!(log, "  PASS: {} of {} cases match the original", v.total, v.total);
            return Ok(Driven { passed: true, lang: lang_name, source: last_src, path: src, rounds: round + 1, log });
        }
        let _ = writeln!(log, "  {} of {} cases differ", v.failed.len(), v.total);
        history = v.text(&sig, &sp, 6);
        if round + 1 == rounds { return Ok(Driven { passed: false, lang: lang_name, source: last_src, path: src, rounds: round + 1, log }); }
    }
    Ok(Driven { passed: false, lang: lang_name, source: last_src, path: PathBuf::new(), rounds, log })
}
fn tail(s: &str, n: usize) -> String { let l: Vec<&str> = s.lines().collect(); l[l.len().saturating_sub(n)..].join("\n") }

/// Run the model. The command receives the prompt on stdin and prints its reply.
fn ask(model: &[String], prompt: &str) -> Result<String, String> {
    use std::io::Write;
    use std::process::Stdio;
    let mut c = Command::new(&model[0]);
    c.args(&model[1..]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut ch = c.spawn().map_err(|e| format!("could not start the model ({}): {e}", model[0]))?;
    ch.stdin.take().unwrap().write_all(prompt.as_bytes()).map_err(|e| e.to_string())?;
    let o = ch.wait_with_output().map_err(|e| e.to_string())?;
    if !o.status.success() { return Err(format!("the model command failed: {}", tail(&String::from_utf8_lossy(&o.stderr), 10))); }
    Ok(String::from_utf8_lossy(&o.stdout).into_owned())
}

/// Split `https://host/v1#model` and refuse an address that would send the key or the code unprotected.
fn address(at: &str) -> Result<(String, &str), String> {
    let (url, name) = at.split_once('#').filter(|x| !x.1.is_empty()).ok_or("add the model's name after a #, as in https://api.openai.com/v1#NAME")?;
    if url.contains(|c: char| c == '@' || c == '\\' || c == '"' || c.is_whitespace() || c.is_control()) { return Err("the model's address may not hold a user name, a space, a quote or a backslash".into()); }
    if let Some(rest) = url.strip_prefix("http://") {
        let host = rest.split(['/', '?']).next().unwrap_or("");
        let host = if host.starts_with('[') { host.split_inclusive(']').next().unwrap_or("") } else { host.split(':').next().unwrap_or("") };
        if !matches!(host, "localhost" | "127.0.0.1" | "[::1]") { return Err("use https:// for a model on another computer: over http:// anyone in between can read the key and the code".into()); }
    }
    Ok((format!("{}/chat/completions", url.trim_end_matches('/')), name))
}

/// Ask a service through the system's curl. The key is read from SQETCH_API_KEY alone, so a key kept for one service is never
/// sent to another, and goes to curl on its input, because other programs can see a command's arguments.
fn ask_api(at: &str, talk: &[Value]) -> Result<String, String> {
    use std::{io::Write, process::Stdio};
    let (url, name) = address(at)?;
    let key = std::env::var(KEY).unwrap_or_default();
    let key = key.trim();
    if key.contains(char::is_control) { return Err("SQETCH_API_KEY holds a line break or another character that no key has".into()); }
    let quote = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    let mut conf = format!("url = \"{}\"\nheader = \"Content-Type: application/json\"\ndata-binary = \"{}\"\n", quote(&url), quote(&json!({ "model": name, "messages": talk }).to_string()));
    if !key.is_empty() { let _ = writeln!(conf, "header = \"Authorization: Bearer {}\"", quote(key)); }
    let mut ch = Command::new("curl").args(["-sS", "--globoff", "--proto", "=https,http", "--connect-timeout", "20", "--max-time", "900", "-w", "\n%{http_code}", "--config", "-"])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| format!("curl is needed to reach a model: {e}"))?;
    ch.stdin.take().unwrap().write_all(conf.as_bytes()).map_err(|e| e.to_string())?;
    let o = ch.wait_with_output().map_err(|e| e.to_string())?;
    if !o.status.success() { return Err(format!("the model could not be reached: {}", tail(&String::from_utf8_lossy(&o.stderr), 3))); }
    let text = String::from_utf8_lossy(&o.stdout);
    let (body, code) = text.rsplit_once('\n').unwrap_or((&text, ""));
    let v: Value = serde_json::from_str(body).unwrap_or_default();
    if let ("200", Some(s)) = (code, v["choices"][0]["message"]["content"].as_str()) { return Ok(s.to_string()); }
    let why = v["error"]["message"].as_str().map_or_else(|| body.chars().take(300).collect::<String>(), String::from);
    let hint = if key.is_empty() && matches!(code, "400" | "401" | "403") { "\nPut the key for this service in the environment variable SQETCH_API_KEY." } else { "" };
    Err(format!("the model's service answered {code}: {}{hint}", why.trim()))
}

#[test]
fn addresses() {
    let ok = |s: &str| address(s).unwrap().0;
    assert_eq!(ok("https://api.openai.com/v1#x"), "https://api.openai.com/v1/chat/completions");
    assert_eq!(ok("http://localhost:11434/v1/#a:b"), "http://localhost:11434/v1/chat/completions");
    assert_eq!(ok("http://[::1]:80/v1#x"), "http://[::1]:80/v1/chat/completions");
    assert_eq!(address("https://openrouter.ai/api/v1#a/b#c").unwrap().1, "a/b#c");
    for bad in ["https://api.openai.com/v1", "https://api.openai.com/v1#", "http://example.com/v1#x", "http://localhost@example.com/v1#x", "http://localhost:1@example.com/v1#x", "http://localhost.example.com/v1#x", "http://127.0.0.1\\.example.com/v1#x", "https://a\"b/v1#x", "https://a\nb/v1#x"] { assert!(address(bad).is_err(), "{bad}") }
}
