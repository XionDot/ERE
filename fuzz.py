#!/usr/bin/env python3
"""Feed ERE damaged copies of a file and look for crashes and hangs.  python3 fuzz.py [seed] [rounds] [file]"""
import collections, os, random, resource, struct, subprocess, sys, tempfile
from pathlib import Path

ERE = str(Path(__file__).resolve().parent / "target/release/ere")
seed, rounds = int((sys.argv + ["1"])[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 1000
ORIG = sys.argv[3] if len(sys.argv) > 3 else "/usr/bin/tar"
src = Path(ORIG).read_bytes()
random.seed(seed)
tmp = tempfile.mkdtemp(prefix="ere-fuzz-")
bad = os.path.join(tmp, "damaged.bin")
env = {**os.environ, "ERE_HOME": tmp, "ERE_NO_LOG": "1"}
count, shown = collections.Counter(), set()
shoff = struct.unpack_from("<Q", src, 40)[0]
eh = max(src.find(b"\x01\x1b\x03\x3b"), 0)
hot = [(0, 64), (64, 1000), (shoff, shoff + 31 * 64), (eh, eh + 6000), (eh + 5000, eh + 25000), (0x300, 0x3000), (0, len(src))]
entry = hex(struct.unpack_from("<Q", src, 24)[0])


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))


for n in range(rounds):
    b = bytearray(src)
    a, z = random.choice(hot)
    for _ in range(random.choice([1, 1, 3, 20])):
        k = random.randrange(min(a, len(b) - 9), min(z, len(b) - 8))
        m = random.random()
        if m < 0.5:
            b[k] = random.randrange(256)
        elif m < 0.8:
            b[k:k + 4] = random.choice([b"\xff" * 4, b"\0" * 4, b"\xff\xff\xff\x7f", b"\0\0\0\x80"])
        else:
            b[k & ~7:(k & ~7) + 8] = random.choice([b"\xff" * 8, b"\0" * 8, b"\xf0" + b"\xff" * 7, struct.pack("<Q", random.getrandbits(63))])
    if random.random() < 0.15:
        b = b[:random.randrange(len(b))]
    Path(bad).write_bytes(b)
    c = random.choice([["report", bad], ["find", bad, "error"], ["callers", bad, "malloc"], ["show", bad, entry], ["diff", ORIG, bad], ["learn", bad]])
    try:
        p = subprocess.run([ERE, *c], capture_output=True, timeout=20, env=env, preexec_fn=limit)
        err = p.stderr.decode(errors="replace")
        what = err.split("panicked at ")[1].split("\n")[0] if "panicked at " in err else None if p.returncode in (0, 1) else f"exit {p.returncode}"
    except subprocess.TimeoutExpired:
        what = "hang"
    count["ok" if what is None else "BAD"] += 1
    if what and (c[0], what) not in shown:
        shown.add((c[0], what))
        keep = os.path.join(tmp, f"case{n}.bin")
        Path(keep).write_bytes(b)
        print(f"{c[0]}: {what}  saved as {keep}")
print(dict(count))
sys.exit(bool(count["BAD"]))
