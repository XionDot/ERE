"""Does a built program work on this machine?  python3 tools/smoke.py PATH/TO/ere [OLDER_ERE]

Reads a small library made here with rustc, turns a function into C, opens the app, and lets `rewrite` use a stand-in
model service that is wrong the first time. With an older program, both must give the same answers. Needs rustc and node."""
import difflib, http.server, json, os, pathlib, re, shutil, subprocess, sys, tempfile, threading, urllib.error, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
ERE, OLD = str(pathlib.Path(sys.argv[1]).resolve()), [str(pathlib.Path(p).resolve()) for p in sys.argv[2:3]]
TMP = pathlib.Path(tempfile.mkdtemp())
KEY = 'test-"key"\\1'
ENV = {**os.environ, "HOME": str(TMP), "USERPROFILE": str(TMP), "SQETCH_API_KEY": KEY}
if not shutil.which("cc") and shutil.which("gcc"): ENV["CC"] = "gcc"
failed = []


def run(*a, exe=ERE):
    r = subprocess.run([exe, *map(str, a)], cwd=TMP, env=ENV, capture_output=True, timeout=300)
    # A crash names the process it happened in, which is never the same twice.
    return r.returncode, re.sub(r"(thread '[^']*') \(\d+\)", r"\1", (r.stdout + r.stderr).decode("utf-8", "replace"))


def check(what, ok, more=""):
    print("ok  " if ok else "FAIL", what, flush=True)
    if not ok: failed.append(what); print(more[-3000:])


version = re.search(r'^version = "(.+)"', (ROOT / "Cargo.toml").read_text(), re.M)[1]
code, out = run("--version")
check(f"starts, and is version {version}", code == 0 and out.strip() == f"ere {version}", out)

(TMP / "mix.rs").write_text('#[no_mangle] pub extern "C" fn mix(a: u32, b: u32) -> u32 { (a ^ b.wrapping_mul(2654435761)).rotate_left(7).wrapping_add(b >> 3) }\n')
lib = TMP / "mix.lib.bin"
subprocess.run(["rustc", "--crate-type", "cdylib", "-O", "-o", str(lib), "mix.rs"], cwd=TMP, check=True)
code, out = run("report", lib)
check("reports on a library", code == 0 and "functions" in out, out)
code, out = run("decompile", lib, "mix", "--check")
check("writes C", code == 0 and "mix(uint32_t" in out, out)
print("     ", out.splitlines()[0] if out else "")

app = subprocess.Popen([ERE, "gui", str(lib), "--no-window"], env=ENV, stdout=subprocess.PIPE, text=True)
try:
    base, key = re.search(r"(http://[^/]+)/#k=([^&]+)", app.stdout.readline()).groups()
    def ask(path, headers, body=None):
        try:
            with urllib.request.urlopen(urllib.request.Request(base + path, body, headers), timeout=60) as r: return r.status, r.read().decode()
        except urllib.error.HTTPError as e: return e.code, ""
    question = json.dumps({"cmd": "report", "args": [str(lib)], "opt": {}}).encode()
    check("the app opens", ask("/", {})[0] == 200)
    # Without a body: the app hangs up on a stranger before reading one, and the refusal can get lost with it.
    check("the app refuses a stranger", ask("/run", {}, b"")[0] == 403)
    check("the app answers its window", '"ok":true' in ask("/run", {"x-sqetch": key}, question)[1])
finally:
    app.kill()

PROGRAM = """```javascript
if (process.env.SQETCH_API_KEY) process.exit(1);
require('readline').createInterface({ input: process.stdin }).on('line', l => {
  const [x, b] = l.split('\\t').map(Number); const a = (x ^ Math.imul(b, 2654435761)) >>> 0;
  console.log((((a << 7) | (a >>> 25)) SIGN (b >>> 3)) >>> 0);
});
```"""
seen = []


class Service(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_POST(self):
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        seen.append((self.path, self.headers["Authorization"], body["model"], [m["role"] for m in body["messages"]]))
        reply = PROGRAM.replace("SIGN", "-" if len(seen) == 1 else "+")
        data = json.dumps({"choices": [{"message": {"content": reply}}]}).encode()
        self.send_response(200); self.send_header("Content-Length", str(len(data))); self.end_headers(); self.wfile.write(data)


service = http.server.HTTPServer(("127.0.0.1", 0), Service)
threading.Thread(target=service.serve_forever, daemon=True).start()
sig = "u32(a:u32, b:u32)"
code, out = run("rewrite", lib, "mix", sig, "--lang", "javascript", "--model", f"http://127.0.0.1:{service.server_port}/v1#some/model")
want = [("/v1/chat/completions", f"Bearer {KEY}", "some/model", r) for r in (["user"], ["user", "assistant", "user"])]
check("rewrites with a model through an API", code == 0 and "PASS" in out and seen == want, f"{out}\n{seen}")
code, out = run("rewrite", lib, "mix", sig, "--model", "http://example.com/v1#m")
check("refuses to send a key unprotected", code == 1 and "https://" in out, out)

if OLD:
    files = [lib, *(p for p in map(pathlib.Path, ("/bin/bash", "/usr/bin/git", "/usr/bin/ssh", "C:/Windows/System32/cmd.exe", "C:/Windows/System32/notepad.exe", "C:/Windows/System32/curl.exe")) if p.exists())]
    for f in files:
        listing = run("functions", f, "--limit", 1000000)[1]
        names = re.findall(r"^(0x[0-9a-f]+) ", listing, re.M)
        some = names[:: max(1, len(names) // 80)]
        asks = [("report", f), ("identify", f), ("functions", f, "--limit", 1000000)] + [(c, f, n) for n in some for c in ("decompile", "show")]
        differ = [a for a in asks if run(*a) != run(*a, exe=OLD[0])]
        more = ""
        for a in differ[:3]:
            new, old = ([run(*a, exe=x)[1] for _ in range(8)] for x in (ERE, OLD[0]))
            more += f"{a[0]} {a[-1]}: new gives {len(set(new))} different answers in 8 runs, old {len(set(old))}\n" + "\n".join(list(difflib.unified_diff(old[0].splitlines(), new[0].splitlines(), "old", "new", lineterm="", n=2))[:30]) + "\n"
        check(f"same {len(asks)} answers as the older program about {f.name}, {len(names)} functions", len(names) > 0 and not differ, more)

shutil.rmtree(TMP, ignore_errors=True)
print(f"\n{len(failed)} failed" if failed else "\nall good")
sys.exit(bool(failed))
