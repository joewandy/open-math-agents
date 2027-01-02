"""Build the source closure in an empty Lean work directory."""
from pathlib import Path
from hashlib import sha256
import re, os, subprocess, sys, graphlib

def report(*xs):
    print(*xs, file=sys.stderr, flush=True)

base = Path('/src')
manifest = Path('Base.txt')
assert os.getuid() != 0 and Path.cwd() == Path('/tmp')
assert set(os.listdir('/sys/class/net')) == {'lo'}
files = {}
for row in manifest.read_text().splitlines():
    fp, name = row.split()
    source = base / name
    assert source.resolve().is_relative_to(base)
    data = source.read_bytes()
    assert sha256(data).hexdigest() == fp, name
    assert source.stem not in files and source.suffix == '.lean'
    files[source.stem] = data.decode()
assert len(files) == 93
report(subprocess.check_output(["lean", "--version"], text=True).strip())
report("Original inputs",len(files),sha256(manifest.read_bytes()).hexdigest())

def order(inputs, deps):
    graph = {}
    for n, s in inputs.items():
        imports = re.findall(r"^import\s+([^\s]+)",s,re.M)
        assert all(q in inputs or q in deps or q.startswith(("Mathlib.","Lean.")) for q in imports), (n, imports)
        graph[n] = [q for q in imports if q in inputs]
    return list(graphlib.TopologicalSorter(graph).static_order())

def compile_file(name, src, strict):
    report("Build", name)
    srcfile = Path(name+".lean")
    srcfile.write_text(src)
    flags = ["-j1"]
    if strict: flags += ["-DwarningAsError=true"]
    child = subprocess.run(["lean", *flags, "-o", name+".olean", srcfile], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,text=True)
    if child.returncode or strict or "warning:" in child.stdout:
        report(child.stdout.rstrip())
    assert not child.returncode and "sorryAx" not in child.stdout and "declaration uses 'sorry'" not in child.stdout, name

def basepass():
    for name in order(files,{}):
        compile_file(name, files[name], False)
    report("PASS 93 source modules")

def extras():
    sources = {}
    for part in ("score","method","reserve"):
        for item in sorted(Path(part).glob("*.lean")):
            if item.stem == "ReserveAudit":
                continue
            assert item.stem not in files and item.stem not in sources
            s = item.read_text()
            report("Source", str(item), sha256(item.read_bytes()).hexdigest())
            if item.stem == "ReserveQuadratic":
                assert s.count("prod_le_prod fun") == 1
                s = s.replace("prod_le_prod fun","prod_le_prod' fun")
            sources[item.stem]=s
    assert len(sources) == 11
    assert set(files) == {q.stem for q in Path(".").glob("*.olean")}
    for mod in order(sources,files):
        compile_file(mod, sources[mod], True)
    report("PASS 11 new and companion modules. The two final results are conditional.")
    assert not any(p.name.startswith("Erdos287") for p in Path(".").glob("*.olean"))

if sys.argv[1] == "clean":
    basepass()
    extras()
