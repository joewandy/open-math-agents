"""Rebuild the same proof on 4.35 from the 93 uncompiled inputs."""
from pathlib import Path
from hashlib import sha256
from graphlib import TopologicalSorter
import re, os, subprocess, runpy

assert os.getuid() != 0 and Path.cwd()==Path('/tmp')
assert not list(Path('.').glob('*.olean'))
assert set(os.listdir('/sys/class/net')) == {'lo'}
assert not any("grh" in s.lower() for s in os.environ["LEAN_PATH"].split(":"))
print(subprocess.check_output(["lean", "--version"],text=True).strip())
adapt=runpy.run_path("g41/formal/tail/adapt.py")["adapt"]
manifest = Path("method/Base.txt")
print("Input list",sha256(manifest.read_bytes()).hexdigest())
modules = {}
for row in manifest.read_text().splitlines():
    fp,path = row.split()
    f = Path(path)
    assert f.suffix == ".lean" and sha256(f.read_bytes()).hexdigest()==fp
    assert f.stem not in modules
    modules[f.stem] = adapt(f.stem, f.read_text())
assert len(modules)==93
for part in ["score","method","reserve"]:
    for f in sorted(Path(part).glob("*.lean")):
        print(f,sha256(f.read_bytes()).hexdigest())
        if f.stem == "ReserveAudit":
            continue
        assert f.stem not in modules
        s=f.read_text()
        if f.stem in ("Circle","Bridge"):
            for p,q in (("if_neg","ite_eq_right"),("if_true","ite_true"),("if_pos","ite_eq_left")):
                s=re.sub(r"\b"+p+r"\b",q,s)
        if f.stem in ("ReserveQuadratic","Mark"):
            s=s.replace("Mathlib.Data.Complex.Basic","Mathlib.Basic.Complex.Basic")
            s=s.replace("Mathlib.Data.Real.Basic","Mathlib.Basic.Real.Basic")
        modules[f.stem]=s
assert len(modules)==104
graph={}
for n,s in modules.items():
    deps = re.findall(r"^import\s+([^\s]+)",s,re.M)
    assert all(q in modules or q.startswith(("Mathlib.","Lean.")) for q in deps), (n, deps)
    graph[n] = [q for q in deps if q in modules]
for n in TopologicalSorter(graph).static_order():
    print("Build",n,flush=True)
    f=Path(n+".lean")
    f.write_text(modules[n])
    p=subprocess.run(["lean","-j1","-s65536","-DwarningAsError=true","-o",n+".olean",f.name],
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode or n in ("ReserveGroups","Mark","PairKernel","PairSplit","ReserveChoice","ReserveLoss"):
        print(p.stdout.rstrip())
    assert not p.returncode and "sorryAx" not in p.stdout, n
print("PASS 104 modules including the conditional bridge",flush=True)
subprocess.run(["lean","-j1","-DwarningAsError=true","--run","reserve/ReserveAudit.lean"],check=True)
