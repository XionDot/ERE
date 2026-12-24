//! Put a folder of your own pages online with Cloudflare Pages. Cloudflare's own tool does the sign-in and the upload;
//! Sqetch never sees the account.
use std::{path::{Path, PathBuf}, process::{Command, Stdio}};

pub struct Plan { pub dir: PathBuf, pub name: String, pub files: usize, pub size: u64, pub held: Vec<String> }
fn walk(d: &Path, root: &Path, p: &mut Plan, deep: usize) -> Result<(), String> { if deep > 30 { return Ok(()) } for e in std::fs::read_dir(d).map_err(|e| format!("{}: {e}", d.display()))?.flatten() { let n = e.file_name().to_string_lossy().into_owned(); let t = e.path(); let rel = t.strip_prefix(root).unwrap_or(&t).display().to_string();
    // Things that must never end up on the open web.
    let l = n.to_lowercase(); if l == ".env" || l.starts_with(".env.") || l == ".git" || l == ".ssh" || l == ".aws" || l == "node_modules" || l == ".npmrc" || l == "credentials.json" || l.starts_with("id_rsa") || l.starts_with("id_ed25519") || l.ends_with(".pem") || l.ends_with(".key") || l.ends_with(".p12") || l == ".wrangler" || l == ".ds_store" { p.held.push(rel); continue }
    let m = std::fs::symlink_metadata(&t).map_err(|e| e.to_string())?; if m.file_type().is_symlink() { p.held.push(format!("{rel} (a link)")) } else if m.is_dir() { walk(&t, root, p, deep + 1)? } else { p.files += 1; p.size += m.len(); if m.len() > 25 << 20 { return Err(format!("{rel} is larger than 25 MB, which Cloudflare Pages does not take")) } if p.files > 20_000 { return Err("more than 20,000 files, which Cloudflare Pages does not take".into()) } } } Ok(()) }
/// What would be put online. Nothing leaves the machine here.
pub fn plan(dir: &str, name: Option<&str>) -> Result<Plan, String> {
    let d = std::fs::canonicalize(dir).map_err(|e| format!("{dir}: {e}"))?; if !d.is_dir() { return Err(format!("{dir} is not a folder. Give the folder that holds index.html")) } if !d.join("index.html").is_file() { return Err(format!("{dir} has no index.html, the page people see first")) }
    let raw = name.map(String::from).unwrap_or_else(|| d.file_name().map_or("site".into(), |n| n.to_string_lossy().into_owned())); let mut n: String = raw.to_lowercase().chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '-' }).collect(); while n.contains("--") { n = n.replace("--", "-") } let n = n.trim_matches('-').chars().take(58).collect::<String>().trim_matches('-').to_string(); if n.is_empty() { return Err("give the site a name of letters, digits and dashes".into()) }
    let mut p = Plan { dir: d.clone(), name: n, files: 0, size: 0, held: vec![] }; walk(&d, &d, &mut p, 0)?; Ok(p)
}
impl Plan { pub fn text(&self) -> String { let mut o = format!("{} files, {}, from {}\nwill be public at https://{}.pages.dev (or a similar name if that one is taken)\n", self.files, crate::what::size(self.size), self.dir.display(), self.name); if !self.held.is_empty() { o += &format!("left out: {}\n", self.held.iter().take(12).cloned().collect::<Vec<_>>().join(", ")) } o } }
pub fn wrangler() -> Command { let own = if cfg!(windows) { "wrangler.cmd" } else { "wrangler" }; let has = std::env::var_os("PATH").is_some_and(|p| std::env::split_paths(&p).any(|d| d.join(own).is_file())); if has { Command::new(own) } else { let mut c = Command::new(if cfg!(windows) { "npx.cmd" } else { "npx" }); c.args(["--yes", "wrangler@4"]); c } }
/// Copy what may go online into a fresh folder, so that what was left out really is.
pub fn stage(p: &Plan) -> Result<PathBuf, String> {
    let to = std::env::temp_dir().join(format!("sqetch-publish-{}", std::process::id())); let _ = std::fs::remove_dir_all(&to); fn copy(a: &Path, b: &Path, root: &Path, held: &[String]) -> std::io::Result<()> { std::fs::create_dir_all(b)?; for e in std::fs::read_dir(a)?.flatten() { let t = e.path(); let rel = t.strip_prefix(root).unwrap_or(&t).display().to_string(); if held.iter().any(|h| *h == rel || *h == format!("{rel} (a link)")) { continue } let u = b.join(e.file_name()); if t.is_dir() { copy(&t, &u, root, held)? } else { std::fs::copy(&t, &u)?; } } Ok(()) }
    copy(&p.dir, &to, &p.dir, &p.held).map_err(|e| e.to_string())?; Ok(to)
}
/// Run one step of Cloudflare's tool and pass on what it says.
fn step(c: &mut Command, say: &mut dyn FnMut(&str)) -> Result<bool, String> {
    let mut k = c.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).env("NO_COLOR", "1").env("FORCE_COLOR", "0").spawn().map_err(|e| format!("Cloudflare's tool could not be started ({e}). It needs Node.js: https://nodejs.org"))?; let (tx, rx) = std::sync::mpsc::channel::<String>();
    let read = |r: Box<dyn std::io::Read + Send>| { let tx = tx.clone(); std::thread::spawn(move || { use std::io::BufRead; for l in std::io::BufReader::new(r).lines().map_while(Result::ok) { let _ = tx.send(l); } }) }; read(Box::new(k.stdout.take().unwrap())); read(Box::new(k.stderr.take().unwrap())); drop(tx); for l in rx { if !l.trim().is_empty() { say(l.trim_end()) } } Ok(k.wait().map_err(|e| e.to_string())?.success())
}
/// The upload. The first time, Cloudflare's tool opens its own sign-in page in the browser.
pub fn run(p: &Plan, say: &mut dyn FnMut(&str)) -> Result<String, String> {
    if !step(wrangler().args(["whoami", "--json"]), &mut |_| {})? { say("Cloudflare's sign-in page is opening in your browser. Sign in there; Sqetch does not see it."); if !step(wrangler().arg("login"), say)? { return Err("the sign-in at Cloudflare was not finished".into()) } }
    // Making the project fails harmlessly when it is there already.
    let _ = step(wrangler().args(["pages", "project", "create", &p.name, "--production-branch", "main"]), &mut |_| {}); let at = stage(p)?; let ok = step(wrangler().args(["pages", "deploy"]).arg(&at).args(["--project-name", &p.name, "--branch", "main", "--commit-dirty=true"]), say); let _ = std::fs::remove_dir_all(&at);
    if ok? { Ok(format!("online. For your own domain: Cloudflare dashboard, Workers & Pages, {}, Custom domains\n", p.name)) } else { Err("Cloudflare did not take the upload; its message is above".into()) }
}
