"""Restore only Counting's omitted module facets. Called inside the join sandbox."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

assert __debug__ and os.getuid() and Path.cwd() == Path("/tmp")
here = Path("g41/formal/analytic")
src = Path("/sources/erdos")
lib = Path("/work/root")
counting = Path("Erdos287/RootDistributionReduction/ModerateTypeI/FirstMellin/SecondPoisson/RoundedWindow/Counting.lean")
manifest = (here / "upstream.new").read_text().splitlines() + (here / "additions").read_text().splitlines()
assert len(manifest) == len(set(manifest)) == 155
modular = []
for line in manifest:
    h, name = line.split("  ")
    path = Path(name)
    data = (src / path).read_bytes()
    assert sha256(data).hexdigest() == h and data == (lib / path).read_bytes(), path
    if re.search(rb"^module\b", data, re.M):
        modular.append(path)
assert modular == [counting], modular
data = (src / counting).read_bytes()
assert sha256(data).hexdigest() == "21f4c990aa7cf4c825b96d0f3477da74b096dc4042e941d05343c25a3a473e6d"
version = subprocess.check_output(["lean", "--version"], text=True)
assert "version 4.35.0," in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
obj = counting.with_suffix(".olean")
assert obj.is_file() and not obj.is_symlink()
assert "Lean " + version.strip() == Path("windows.txt").read_text().splitlines()[0]
print("Verified 155 source hashes. Only Counting uses the Lean module system.")
print("Pinned Counting.lean", sha256(data).hexdigest())
# Neither Counting nor any unsealed sibling in /tmp may participate in this rebuild.
# Its imports are Arithmetic and Mathlib.Analysis.SpecialFunctions.Log.Basic.
with tempfile.TemporaryDirectory(dir="/tmp") as td:
    td = Path(td)
    (td / counting).parent.mkdir(parents=True)
    (td / counting).write_bytes(data)
    paths = os.environ["LEAN_PATH"].split(":")
    assert paths[0] == "/tmp" and all(p.startswith("/work/root/") for p in paths[1:])
    env = dict(os.environ, LEAN_PATH=":".join(paths[1:]))
    subprocess.run(["lean", "-j1", "-s65536", "-DautoImplicit=false", "-o", obj, counting],
                   cwd=td, env=env, check=True, stdin=subprocess.DEVNULL)
    original = obj.read_bytes()
    fresh = (td / obj).read_bytes()
    print("Archived Counting.olean", sha256(original).hexdigest())
    print("Rebuilt  Counting.olean", sha256(fresh).hexdigest())
    assert original and original == fresh
    for suffix in (".olean.server", ".olean.private", ".ir"):
        p = counting.with_suffix(suffix)
        if suffix == ".ir" and not (td / p).exists():
            continue
        assert (td / p).is_file() and not (td / p).is_symlink()
        side = (td / p).read_bytes()
        assert side and not p.exists() and not p.is_symlink()
        with p.open("xb") as out:
            out.write(side)
        print("Restored", str(p), len(side), sha256(side).hexdigest())
print("PASS rebuilt Counting.olean identical to sealed object")

# Use the symbolic expansion from G41ClosedReadout at the one point
# where direct reflexivity would try to evaluate a power tower.
joint = here / "G41Joint.lean"
before = joint.read_bytes()
assert sha256(before).hexdigest() == "d5b152408ab92428917def55273737e07bbd3d0f3eb6302b72fc14ff4081a1d6"
statement = "theorem same : Middle ↔ Power.residue cut :=".encode()
old = statement + b" Iff.rfl\n"
new = statement + """ by
  have tower (r : ℕ) : Family.threshold r = (2 : ℕ) ^ (2 ^ r : ℕ) := rfl
  have index (j r : ℕ) : Family.exponent j r = 10000*j*(11*2^r)^2 := rfl
  have expand : cut = (2 : ℕ) ^ (2 ^ (10000*4083*(11*2^4079)^2) : ℕ) :=
    (congrArg Family.threshold (index 4083 4079)).trans (tower _)
  rewrite [expand]
  exact Iff.rfl
""".encode()
assert before.count(old) == 1
after = before.replace(old, new)
assert after.replace(new, old) == before
joint.write_bytes(after)
print("G41Joint.same proof only, original then temporary SHA-256",
      sha256(before).hexdigest(), sha256(after).hexdigest())
