#!/usr/bin/env python3
"""Is this build of ERE still right, and is it faster? Compares with objdump and with baseline.json.

  python3 check.py            test every file in corpus.txt (and common system programs)
  python3 check.py --save     accept the current numbers as the new baseline
"""
import json, os, re, shutil, statistics, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ERE = str(HERE / "target/release/ere")
RUNS = 15
SLOWER = 1.6        # a median this much above the baseline fails (loose: shared CI hosts are noisy)
IMPORTS = ["malloc", "free", "strlen", "memcpy", "strcmp"]
WORDS = ["error", "invalid"]
# An empty home, so learned names and logs neither help nor hurt the measurement.
HOME = tempfile.mkdtemp(prefix="ere-check-")
ENV = {**os.environ, "ERE_HOME": HOME, "ERE_NO_LOG": "1"}


def run(*a):
    return subprocess.run([ERE, *a], capture_output=True, text=True, env=ENV, errors="replace")


def corpus():
    out = []
    f = HERE / "corpus.txt"
    lines = f.read_text().splitlines() if f.exists() else []
    for l in lines + ["/usr/bin/tar", "/usr/bin/git", "/usr/bin/bash", shutil.which("python3") or ""]:
        p = os.path.realpath(os.path.expanduser(l.split("#")[0].strip()))
        if os.path.isfile(p) and p not in out and run("callers", p, "0x1").returncode == 0:
            out.append(p)
    return out


def truth(path):
    """Call sites of each import, from objdump. Its names cover PLT calls only, so ERE may find more."""
    t = {n: set() for n in IMPORTS}
    p = subprocess.Popen(["objdump", "-d", "--no-show-raw-insn", path], stdout=subprocess.PIPE, text=True, errors="replace")
    pat = re.compile(r"^\s*([0-9a-f]+):\t(?:bnd )?(?:call|jmp)\S*\s.*<(" + "|".join(IMPORTS) + r")(?:@@?[\w.]+)?(?:@plt)?>\s*$")
    plt = False
    for l in p.stdout:
        if l.startswith("Disassembly of section"):
            plt = ".plt" in l  # the import stubs themselves are not callers
        m = None if plt else pat.match(l)
        if m:
            t[m[2]].add(int(m[1], 16))
    p.wait()
    return t


def median_ms(*a):
    t = []
    for _ in range(RUNS):
        s = time.perf_counter()
        subprocess.run([ERE, *a], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=ENV)
        t.append((time.perf_counter() - s) * 1000)
    return round(statistics.median(t), 2)


def main():
    if subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=HERE).returncode:
        sys.exit("build failed")
    files = corpus()
    if not files:
        sys.exit("no x86-64 ELF files to test; add some paths to corpus.txt")
    have_objdump = bool(shutil.which("objdump"))
    if not have_objdump:
        print("objdump is not installed, so references are NOT being checked (install binutils)")
    base_file = HERE / "baseline.json"
    base = json.loads(base_file.read_text()) if base_file.exists() else {}
    now, bad = {}, []
    for f in files:
        name = os.path.basename(f)
        r = {}
        st = run("selftest", f).stdout
        g = {k: v for l in st.splitlines() if l.startswith("{") for k, v in json.loads(l).items()}
        if g["wrong_length"]:
            bad.append(f"{name}: {g['wrong_length']} instructions measured wrongly")
        sites = missed = 0
        if have_objdump:
            for imp, want in truth(f).items():
                if not want:
                    continue
                o = run("callers", f, imp, "--json")
                got = {int(x["site"], 16) for x in json.loads(o.stdout)["refs"]} if o.returncode == 0 else set()
                sites += len(want)
                missed += len(want - got)
        if missed:
            bad.append(f"{name}: missed {missed} of {sites} call sites that objdump sees")
        rep = run("report", f).stdout
        r["unknown_pct"] = float(re.search(r"^unknown\s+\d+\s+([\d.]+)%", rep, re.M)[1])
        for k in ("assert", "table"):
            n, ok = g[f"{k}_names"], g["assert_right" if k == "assert" else "table_names_inside_symbol"]
            if n >= 50:
                r[f"{k}_right_pct"] = round(100 * ok / n, 1)
        imp = next((i for i in IMPORTS if run("callers", f, i).returncode == 0), None)
        r["find_ms"] = median_ms("find", f, WORDS[0])
        if imp:
            r["callers_ms"] = median_ms("callers", f, imp)
        r["report_ms"] = median_ms("report", f)
        old = base.get(f, {})
        cells = []
        for k, v in r.items():
            o = old.get(k)
            cells.append(f"{k} {v}" + (f" (was {o})" if o is not None and o != v else ""))
            if o is None:
                continue
            if k.endswith("_ms") and v > o * SLOWER and v - o > 0.5:
                bad.append(f"{name}: {k} went from {o} to {v}")
            if k == "unknown_pct" and v > o + 0.05:
                bad.append(f"{name}: unknown functions went from {o}% to {v}%")
            if k.endswith("right_pct") and v < o - 0.5:
                bad.append(f"{name}: {k} went from {o}% to {v}%")
        now[f] = r
        print(f"{name}: {sites - missed}/{sites} call sites, {g['instructions']:,} instructions checked\n    " + ", ".join(cells))
    shutil.rmtree(HOME, ignore_errors=True)
    if bad:
        print("\nFAILED\n  " + "\n  ".join(bad))
        if "--save" in sys.argv:
            print("baseline not saved")
        sys.exit(1)
    print("\nPASSED" + ("" if base else " (no baseline yet; run with --save to set one)"))
    if "--save" in sys.argv:
        base_file.write_text(json.dumps({**base, **now}, indent=1) + "\n")
        print("baseline saved")


main()
