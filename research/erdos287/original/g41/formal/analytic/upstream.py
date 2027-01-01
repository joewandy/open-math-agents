"""Compile the unbuilt portion of the pinned source tree. Use its own options."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess

assert __debug__ and os.getuid() and Path.cwd() == Path("/tmp")
here = Path("g41/formal/analytic")
src = Path("/sources/erdos")
lib = Path("/work/root")
assert sha256((here / "upstream.all").read_bytes()).hexdigest() == "ca74aa7e7df777121fea7ba7c979c3260b9aba812d5dde7aad0b6ea2a1238f85"
assert sha256((here / "upstream.new").read_bytes()).hexdigest() == "fef3914ebf45194f383dc6d149ba9688cbac09ffa913d9bfdb7f7d5bf8343668"
for root in (lib, src):
    assert sha256((root / "lakefile.toml").read_bytes()).hexdigest() == "198b7500d853323dbed61fba59d2d9485b8da34caace420eec9aa415e69d687c"
    subprocess.run(["sha256sum", "--check", "--strict", "--status", here.resolve() / "upstream.all"],
                   cwd=root, check=True)
files = (here / "upstream.new").read_text().splitlines()
assert len(set(files)) == len(files) == 153
assert set(files) <= set((here / "upstream.all").read_text().splitlines())
outputs = [Path(line.split("  ")[1]).with_suffix(".olean").name
           for line in (here.parent / "tail/sources.sha256").read_text().splitlines()]
assert len(set(outputs)) == len(outputs) == 296
assert all(Path(x).is_file() and Path(x).stat().st_size for x in outputs)
subprocess.run(["cp", "-as", "/work/root/.lake/build/lib/lean/Erdos287/.", "Erdos287/"], check=True)
print("Upstream lean -j1 -s65536 -DautoImplicit=false")
for entry in files:
    h, s = entry.split("  ")
    p = Path(s)
    q = p.with_suffix(".olean")
    assert s.startswith("Erdos287/") and not p.is_symlink() and not q.is_symlink()
    assert not p.exists() and not q.exists()
    p.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src / s, p)
    assert sha256(p.read_bytes()).hexdigest() == h
    print("Upstream", s, h)
    subprocess.run(["lean", "-j1", "-s65536", "-DautoImplicit=false", "-o", q, p],
                   check=True, stdin=subprocess.DEVNULL)
    assert q.stat().st_size > 0
    outputs.append(str(q))
Path("base.outputs").write_text("\n".join(outputs)+"\n")
print("PASS 296 original modules and 153 new upstream modules")
