"""Rebuild the public certificates against the stronger window conclusion.

Run in g27/box.sh only. Progress is on stderr. The tar stream on stdout
is a private intermediate linking this expensive stage to the short one.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

assert __debug__ and os.getuid() and Path.cwd() == Path("/tmp")
assert not list(Path(".").rglob("*.olean"))
os.environ["LEAN_NUM_THREADS"] = "1"
flags = ["-j1", "-s65536", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DElab.async=false", "-DwarningAsError=true"]
allowed = {"propext", "Quot.sound", "Classical.choice"}
pin = "a02956c8bd80b3b7afcbfef79ce04030e0b91c0d"
archive = Path("proof.tar.gz")
blocks = [f"WindowBlock{i:05d}" for i in range(13664, 17505, 16)]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
print(version, *flags, file=sys.stderr, flush=True)


def digest(content):
    return hashlib.sha256(content).hexdigest()


def file_hash(name):
    return digest(Path(name).read_bytes())


assert file_hash(archive) == "11a6d0698229197f8db6ac7508f71a877920f03b09315e5c8a7b9a08dbe13315"
assert file_hash("JoinWindows.lean") == "f03d4c582cec7fba6f7fa22cf391b2f6f781b557a7d85d62a1d6f3bfcfd0ff47"
manifest = ""
with tarfile.open(archive) as tar:
    for name in ["RowPrimality", *blocks]:
        p = Path(name+".lean")
        member = tar.getmember("erdos-287-lean-"+pin+"/Lean/"+p.name)
        assert member.isfile() and not p.exists() and member.size < 100000
        p.write_bytes(tar.extractfile(member).read())
        manifest += file_hash(p)+"  "+p.name+"\n"
assert digest(manifest.encode()) == "9412ed09822ca16a33bf442f0df40e76ad5f0dbc7d1071326e7400a7a76890d5"
assert sum(Path(b+".lean").read_text().count("    ⟨") for b in blocks) == 3850

rows = [line.strip()[:-1] for b in blocks for line in Path(b+".lean").read_text().splitlines()
        if line.startswith("    ⟨")]
assert len(rows) == 3850
for line in rows:
    assert re.fullmatch(r"⟨[0-9]+,[0-9]+,[0-9]+,[.a-z()0-9 ]+⟩", line), line[:55]

# Retain all certificate terms verbatim. Each right endpoint is the
# actual certified value. Kernel evaluation proves overlap at each step.
def right(row):
    q, r = row[1:].split(",")[:2]
    return f"(27182818283 * {q} ^ {r} / 5000000000)"


lo = "(1053741 * 2^16970 / 1000000)"
hi = "(27182818283 * 10762645280393 ^ 509 / 5000000000)"
assert right(rows[-1]) == hi
nparts = 4
blocks = []
for i in range(0, len(rows), nparts):
    seq = rows[i:i+nparts]
    lbl = str(13664+i)
    name = "WindowQ"+lbl
    blocks.append(name)
    left = right(rows[i-1]) if i else lo
    Path(name+".lean").write_text(
        "import JoinWindows\nnamespace LocalGap287\nset_option maxHeartbeats 8000000\n"
        "set_option maxRecDepth 25000\nset_option exponentiation.threshold 50000\n"
        f"theorem block{lbl} : Window {left} {right(seq[-1])} := by\n"
        "  apply covers_sound [\n    "+",\n    ".join(seq)+"]\n  decide +kernel\n"
        f"#print axioms block{lbl}\nend LocalGap287\n")
assert len(blocks) == 963

checks = ["RowPrimality", "JoinWindows", *blocks]
start = time.monotonic()


def run(*cmd):
    proc = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError((cmd, proc.returncode, proc.stdout[:850], proc.stdout[850:][-1800:]))
    return proc.stdout


def check(name):
    src = name+".lean"
    obj = name+".olean"
    assert not Path(obj).exists()
    text = Path(src).read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|trustCompiler|ofReduceBool|run_cmd)\b", text)
    if name in blocks:
        assert re.findall(r"^import (\S+)", text, re.M) == ["JoinWindows"]
    queries = re.findall(r"^#print axioms (\S+)", text, re.M)
    assert queries and len(queries) == len(set(queries))
    if name in blocks:
        assert queries[-1] == "block"+name[-5:]
    msg = run("lean", *flags, "-o", obj, src)
    assert Path(obj).stat().st_size
    answers = []
    for n, line in zip(queries, re.sub(r",\n +", ", ", msg).splitlines(), strict=True):
        f = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
        assert f and (f[1] == n or f[1].endswith("."+n)), (n, line)
        axioms = set(f[2].split(", ")) if f[2] else set()
        assert axioms <= allowed, (n, axioms)
        answers.append(f[1]+"=" + ",".join(sorted(axioms)))
    replay = run("leanchecker", "-v", name)
    assert replay.strip() == "replaying "+name, (name, replay[:500])
    return " ".join((name, file_hash(src), file_hash(obj), "replayed", *answers))

reports = {}
with tarfile.open(fileobj=sys.stdout.buffer, mode="w|") as out:
    def retain(name, result):
        reports[name] = result
        Path(name+".report").write_text(result+"\n")
        for ext in (".olean", ".report"):
            out.add(name+ext, recursive=False)
        print(len(reports), name, "checked", round(time.monotonic()-start, 1),
              file=sys.stderr, flush=True)

    for name in checks[:2]:
        retain(name, check(name))
    with ThreadPoolExecutor(max_workers=2) as pool:
        running = {pool.submit(check, m): m for m in blocks}
        try:
            for f in as_completed(running):
                retain(running[f], f.result())
        except BaseException:
            for f in running:
                f.cancel()
            raise
    assert set(reports) == set(checks)
    events = dict(r.split() for r in Path("/sys/fs/cgroup/memory.events").read_text().splitlines())
    assert events["oom"] == events["oom_kill"] == "0"
    result = ["Lean "+version, "Options "+" ".join(flags),
              "Script "+file_hash("blocks.py"), "Archive "+file_hash(archive),
              "Sources "+digest(manifest.encode())]
    result.extend(reports[m] for m in checks)
    result.append("PASS 3850 rows from 241 inputs, 965 fresh builds and 965 kernel replays")
    Path("windows.txt").write_text("\n".join(result)+"\n")
    out.add("windows.txt", recursive=False)
print(result[-1], file=sys.stderr, flush=True)
