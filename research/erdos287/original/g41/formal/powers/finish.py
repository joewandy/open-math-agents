"""Check the first-stage reports and build the joint reduction in g27/box.sh."""
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import subprocess

if not __debug__:
    raise RuntimeError("Use unoptimised Python")
assert os.getuid() and Path.cwd() == Path("/tmp")
os.environ["LEAN_NUM_THREADS"] = "1"
flags = ["-j1", "-s65536", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DElab.async=false", "-DwarningAsError=true"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
allowed = {"propext", "Quot.sound", "Classical.choice"}


def digest(file):
    file = Path(file)
    assert file.is_file() and not file.is_symlink()
    return sha256(file.read_bytes()).hexdigest()


def run(*args):
    job = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if job.returncode:
        raise RuntimeError((args, job.returncode, job.stdout[:950], job.stdout[950:][-1600:]))
    return job.stdout


assert digest("blocks.py") == "1da017c28cc4c990c5209ec18d0f97593c835980ee1d19e5153210045acbca25"
assert digest("join.py") == "3db131c6ff33a8891304253f0574829c77aac3f432afdbc7dcb670789e1e3d5e"
assert digest("JoinWindows.lean") == "f03d4c582cec7fba6f7fa22cf391b2f6f781b557a7d85d62a1d6f3bfcfd0ff47"
lines = Path("windows.txt").read_text().splitlines()
assert lines[:5] == ["Lean "+version, "Options "+" ".join(flags),
                    "Script "+digest("blocks.py"),
                    "Archive 11a6d0698229197f8db6ac7508f71a877920f03b09315e5c8a7b9a08dbe13315",
                    "Sources 9412ed09822ca16a33bf442f0df40e76ad5f0dbc7d1071326e7400a7a76890d5"]
assert lines[-1] == "PASS 3850 rows from 241 inputs, 965 fresh builds and 965 kernel replays"
print(version, *flags)
for f in ["windows.txt", "join.py", "finish.py"]:
    print(f, digest(f))
checks = ["RowPrimality", "JoinWindows", *("WindowQ"+str(i) for i in range(13664,17513,4))]
assert len(checks) == 965
assert set(Path(".").glob("*.olean")) == {Path(n+".olean") for n in checks}
def regenerated():
    """Recover the complete expected source digest for each report from the pinned archive."""
    import tarfile
    root = "erdos-287-lean-a02956c8bd80b3b7afcbfef79ce04030e0b91c0d/Lean/"
    assert "Archive "+digest("proof.tar.gz") == lines[3]
    with tarfile.open("proof.tar.gz", "r:gz") as archive:
        def source(name):
            item = archive.getmember(root+name+".lean")
            assert item.isfile() and 0 < item.size < 100000
            return archive.extractfile(item).read()

        public = source("RowPrimality")
        table = []
        for start in range(13664, 17505, 16):
            block = source(f"WindowBlock{start}").decode()
            rows = re.findall(r"^    (⟨(\d+),(\d+),\d+,[.a-z()0-9 ]+⟩)[,\]]$", block, re.M)
            assert len(rows) == (10 if start == 17504 else 16), start
            table.extend(rows)
    assert len(table) == 3850
    hashes = {"RowPrimality": sha256(public).hexdigest(), "JoinWindows": digest("JoinWindows.lean")}
    previous = "(1053741 * 2^16970 / 1000000)"
    for i, name in enumerate(checks[2:]):
        part = table[i*4:(i+1)*4]
        _, base, power = part[-1]
        last = f"(27182818283 * {base} ^ {power} / 5000000000)"
        theorem = "block"+name.removeprefix("WindowQ")
        terms = ",\n    ".join(r[0] for r in part)
        code = f"""import JoinWindows
namespace LocalGap287
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 50000
theorem {theorem} : Window {previous} {last} := by
  apply covers_sound [
    {terms}]
  decide +kernel
#print axioms {theorem}
end LocalGap287
"""
        hashes[name] = sha256(code.encode()).hexdigest()
        previous = last
    assert previous == "(27182818283 * 10762645280393 ^ 509 / 5000000000)"
    return hashes


expected = regenerated()
assert set(expected) == set(checks)

reports = {}


def register(n, deps):
    assert n not in reports and deps <= allowed
    reports[n] = deps


for n, line in zip(checks, lines[5:-1], strict=True):
    assert Path(n+".report").read_text() == line+"\n"
    key, src, obj, status, *answers = line.split()
    assert src == expected[n], n
    assert key == n and obj == digest(n+".olean") and status == "replayed" and answers
    if n.startswith("WindowQ"):
        assert len(answers) == 1 and answers[0].startswith("LocalGap287.block"+n[7:]+"=")
    if n == "JoinWindows":
        assert src == digest(n+".lean")
    for pair in answers:
        q, deps = pair.split("=")
        register(q, set(deps.split(",")) if deps else set())
assert len(reports) == 967
print("Exact regenerated source hashes match all 965 reports")
print("Verified", len(reports), "initial axiom reports and", len(checks), "module hashes")

root = Path("/src")
inputs = {
    "lean/Exclusion.lean": "5e30258874806b86f597d6f41294f50daab6da4b7f9814c698cea6abf98fcb63",
    "g33/lean/G33Count.lean": "42a62920320cc60e8316bdb39a2251774d06cce9b33471ae1b28a87f798ab1c2",
    "g41/family/G41Family.lean": "e0b4308e664dd635d1716bbe79855686c7cfd83e0b6fa78fd0c70ed1d82386b0",
    "g41/formal/h2/G41Sloan.lean": "1ad784d28a646d1338d6c956a54cb191497e0dcfbb03e9b00c5482f4d066d6fd",
    "g41/formal/h2/G41Receipt.lean": "7a9396a0c79ee7f53a53bf7c7590b630af516b9d90a793a7784f027938d39aef",
    "g41/formal/h2/G41Day.lean": "a1542cebc56ddbb28180ed16899ed504d9c427e5c752017e1ad3f94d847cb40f",
}
for file, h in inputs.items():
    p = root/file
    assert digest(p) == h and not Path(p.name).exists()
    Path(p.name).write_bytes(p.read_bytes())
extra = {
    "G41SloanRows": "e01852ca260b6a809242ce24121cc0dd82bddbef586ead03bcbc29eaa790e78b",
    "G41PowerWindow": "a176ad5176291ce2ba692af94752cc3b8a9bc4dc272ebeef2e9d41b380380c0a",
    "G41PowerFinish": "5ca6ef417f89631b753259a4ef5164cd0977cac58f68381b69eb875db4a86e84",
}
for n, h in extra.items():
    assert digest(n+".lean") == h
runpy.run_path("join.py")

checked = set(checks)
added = [Path(p).stem for p in inputs]+list(extra)+["G41PowerJoin"]


def compile_source(name, readback):
    src = name+".lean"
    obj = name+".olean"
    body = Path(src).read_text()
    assert not Path(obj).exists()
    for m in re.findall(r"^import (\S+)", body, re.M):
        assert m in checked or m.startswith("Mathlib."), m
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|trustCompiler|ofReduceBool|run_cmd)\b", body)
    queries = re.findall(r"^#print axioms (\S+)", body, re.M)
    assert queries and len(set(queries)) == len(queries)
    msg = run("lean", *flags, "-o", obj, src)
    assert Path(obj).stat().st_size
    for short, line in zip(queries, re.sub(r",\n +", ", ", msg).splitlines(), strict=True):
        f = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
        assert f and (f[1] == short or f[1].endswith("."+short)), (short, line)
        deps = set(f[2].split(", ")) if f[2] else set()
        if readback:
            assert short == f[1] and deps == reports[short]
        else:
            register(f[1], deps)
            print(f[1], ",".join(sorted(deps)))
    assert run("leanchecker", "-v", name).strip() == "replaying "+name
    print(name, digest(src), len(queries), "replayed")
    checked.add(name)


for n in added:
    compile_source(n, False)
for nm in ["complete", "narrowed", "noCandidate", "afterDay", "afterUpper"]:
    assert "Gap287.G41.Power."+nm in reports
audit = "G41PowerRead"
Path(audit+".lean").write_text("import G41PowerJoin\n\n"+"".join(
    "#print axioms "+n+"\n" for n in reports))
compile_source(audit, True)
events = dict(row.split() for row in Path("/sys/fs/cgroup/memory.events").read_text().splitlines())
assert events["oom"] == events["oom_kill"] == "0"
assert len(reports) == 1016 and len(added) == 10
print("PASS", len(reports), "matching axiom reports on fresh import and", len(added)+1,
      "additional kernel replays")
