"""Strict local build and dependency reports for the large-modulus proof."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess as sp
import sys

assert __debug__ and os.getuid() and Path.cwd() == Path("/tmp")
here = Path("g41/formal/analytic")
tail = here.parent / "tail"
sys.path.insert(0, str(tail.resolve()))
from adapt import adapt

flags = "-j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false -DwarningAsError=true".split()
allowed = {"propext", "Quot.sound", "Classical.choice"}


def digest(f):
    p = Path(f)
    assert p.is_file() and not p.is_symlink()
    return sha256(p.read_bytes()).hexdigest()


def execute(*args):
    proc = sp.run(args, stdin=sp.DEVNULL, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if proc.returncode:
        print(proc.stdout[:2400], proc.stdout[2400:][-2000:])
        raise RuntimeError((args, proc.returncode))
    return proc.stdout.strip()


def source_rows(f):
    return [(h, Path(p)) for h, p in (line.split("  ", 1)
            for line in Path(f).read_text().splitlines())]


def validate_env():
    version = execute("lean", "--version")
    assert "version 4.35.0," in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
    print(version)
    assert execute("python", "-IB", "/tools/check.py") == (tail / "inputs.txt").read_text().strip()
    print("Pinned external files match", digest(tail / "inputs.txt"))
    print("Local lean", *flags)


def expected_base():
    before = {p.stem for _, p in source_rows(tail / "sources.sha256")}
    upstream = {p.with_suffix(".olean") for _, p in source_rows(here / "upstream.new")}
    assert len(before) == 296 and len(upstream) == 153
    return before, upstream


def assert_objects(names, paths):
    expected = paths | {Path(n + ".olean") for n in names}
    assert expected == set(Path(".").rglob("*.olean"))
    assert all(not f.is_symlink() and f.stat().st_size > 0 for f in expected)
    sp.run(["cp", "-as", "/work/root/.lake/build/lib/lean/Erdos287/.", "Erdos287/"], check=True)


def check_text(name, text):
    if name == "KimGap":
        assert text == Path("/tools/KimGap.lean").read_text()
        text = text.replace("It does not introduce an axiom or assert", "")
    assert not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|sorryAx|trustCompiler|ofReduceBool|run_cmd)\b", text), name


def reports(queries, response):
    messages = re.sub(r",\n +", ", ", response).splitlines()
    assert len(messages) == len(queries), (len(queries), messages[:4])
    out = {}
    for query, msg in zip(queries, messages, strict=True):
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", msg)
        assert m and (m[1] == query or m[1].endswith("."+query)), (query, msg)
        deps = set(m[2].split(", ") if m[2] else ())
        assert deps <= allowed, (query, deps)
        assert m[1] not in out or deps == out[m[1]]
        out[m[1]] = deps
    return out


def compile_one(name, body):
    source = Path(name + ".lean")
    obj = source.with_suffix(".olean")
    assert not source.exists() and not obj.exists()
    check_text(name, body)
    queries = re.findall(r"^#print axioms (\S+)$", body, re.M)
    source.write_text(body)
    result = execute("lean", *flags, "-o", obj, source)
    assert obj.stat().st_size > 0
    # A successful proof may leave a ring_nf suggestion when a ring
    # tactic only normalises one subgoal. Keep these notices separate
    # from the axiom reports, and reject any other non-report output.
    hint = ("Try this:\n  [apply] ring_nf\n  \n"
            "  The `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.\n    \n"
            "  Note that `ring` works primarily in *commutative* rings. If you have a "
            "noncommutative ring, abelian group or module, consider using `noncomm_ring`, "
            "`abel` or `module` instead.")
    n = result.count(hint)
    if n:
        print("Informational ring_nf suggestions", name, n)
        result = result.replace(hint+"\n", "").removesuffix(hint).strip()
    out = reports(queries, result)
    print(name, digest(source), len(queries))
    return len(queries), out


def check_targets(mod, targets):
    assert len(set(targets)) == len(targets)
    Path("Reports.lean").write_text("import " + mod + "\n" +
        "".join("#print axioms " + n + "\n" for n in targets))
    result = reports(targets, execute("lean", *flags, "Reports.lean"))
    assert set(result) == set(targets)
    for t in targets:
        print(t, sorted(result[t]))
    return result


def replay(mod, targets):
    sp.run(["lean", "-j1", "-DwarningAsError=true", "--run", "/tools/Closure.lean", mod, *targets],
           check=True, stdin=sp.DEVNULL)
    events = dict(line.split() for line in Path("/sys/fs/cgroup/memory.events").read_text().splitlines())
    assert events["oom"] == events["oom_kill"] == "0"


def more_upstream():
    files = source_rows(here / "additions")
    assert len(files) == 2
    for h, p in files:
        src = Path("/sources/erdos") / p
        obj = p.with_suffix(".olean")
        assert digest(src) == h == digest(Path("/work/root") / p)
        assert not obj.is_symlink() and not obj.exists() and not p.exists()
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(src.read_bytes())
        print("Upstream", p, h)
        sp.run(["lean", "-j1", "-s65536", "-DautoImplicit=false", "-o", obj, p],
               check=True, stdin=sp.DEVNULL)
        assert obj.stat().st_size > 0
    return {p.with_suffix(".olean") for _, p in files}


def build():
    validate_env()
    built, upstream = expected_base()
    assert_objects(built, upstream)
    upstream |= more_upstream()
    manifest = here / "sources.sha256"
    print("Sources", digest(manifest))
    assert digest(manifest) == "d4235dd58b6da3d06b72e2007ba71f6d8c0221d12e581aa0d77e58d96e8bad7e"
    externals = set((here / "externals").read_text().splitlines())
    assert all(n.startswith(("Erdos287.", "BombieriVinogradov.", "Mathlib.", "ChenTheorem.")) for n in externals)
    used = set()
    answers = {}
    count = 0
    for h, src in source_rows(manifest):
        name = src.stem
        assert name not in built and digest(src) == h
        body = src.read_text()
        if here not in src.parents:
            if src.parts[0] == "g39":
                assert digest(Path("/tools") / src.name) == h
            else:
                assert src.parts[0] == "g41"
                body = adapt(name, body)
        for dep in re.findall(r"^import (\S+)", body, re.M):
            if dep in externals:
                used.add(dep)
            else:
                assert dep in built, (name, dep)
        n, result = compile_one(name, body)
        count += n
        for k, v in result.items():
            assert k not in answers or answers[k] == v
            answers[k] = v
        built.add(name)
    assert used == externals and name == "G41Closed" and len(built) == 616
    print("Checked 320 files with", count, "reports on", len(answers), "distinct declarations")
    compile_one("G41ClosedReadout", (here / "G41ClosedReadout.lean").read_text())
    built.add("G41ClosedReadout")
    targets = (here / "targets.txt").read_text().splitlines()
    check_targets("G41ClosedReadout", targets)
    replay("G41ClosedReadout", targets)
    outputs = sorted([n+".olean" for n in built] + [str(p) for p in upstream])
    assert len(outputs) == 772
    Path("checked.outputs").write_text("\n".join(outputs)+"\n")
    print("PASS 617 local modules, 155 additional upstream modules and", len(targets), "final targets")


if __name__ == "__main__":
    build()
