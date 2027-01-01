"""Recover all 965 lower inputs, then replay both endpoints in one empty kernel."""
from pathlib import Path
import re
import sys
import subprocess as sp
import runpy
import os

here = Path('g41/formal/analytic')
sys.path.insert(0, str(here.resolve()))
from verify import (digest, validate_env, compile_one, source_rows, expected_base,
                    check_targets, replay, assert_objects, flags, allowed, execute)

prior = here.parent/'powers'
version = execute("lean", "--version")
validate_env()
# Byte-level receipt check independent of the definitional equality in Lean.
# Restore only the declaration name and the two original strict bounds.
from hashlib import sha256
middle = (here/"G41Joint.lean").read_text().split("\ndef Middle : Prop :=\n")
assert len(middle) == 2
decl = middle[1].split("\n\ntheorem same", 1)[0].splitlines()
assert len(decl) == 11
assert decl[1:3] == [
    "    (27182818283 * 10762645280393^509 / 5000000000) < B →",
    "    B < (2 : ℕ) ^ (2 ^ (10000 * 4083 * (11 * 2^4079)^2) : ℕ) →",
]
decl[1:3] = [
    "    (1053741 * 2^16970 / 1000000) < B →",
    "    B < ((2 : ℕ) ^ (2 ^ (262144 * (145 * 2^95000000000)^8 - 2)) * 2 ^ ((145 * 2^95000000000)^10)) →",
]
excerpt = "def H2 : Prop :=\n" + "\n".join(decl)
assert sha256(excerpt.encode()).hexdigest() == "d933187664bcc0028d5d8c921a6028447f4895fe721f7d4554e46b9e2d075629"
print("H2 receipt 164637 lines 33–44 reproduced after restoring name and strict bounds")
# The table of the lower replay already independently regenerated from
# every row supplies the reference source hashes and per-theorem checks.
assert digest(prior/'windows.txt') == "e8d017248970eeddec6018b357818033396ca217473a3332477c9b37c9301a83"
old = (prior/'windows.txt').read_text().splitlines()
cur = Path('windows.txt').read_text().splitlines()
assert len(old) == len(cur) == 971
assert cur[0] == "Lean "+version and cur[1] == "Options "+" ".join(flags)
assert cur[3:5] == old[3:5] and cur[-1] == old[-1]
assert cur[-1] == "PASS 3850 rows from 241 inputs, 965 fresh builds and 965 kernel replays"
assert cur[2] == "Script "+digest("blocks.py")
assert Path("blocks.py").read_bytes() == (prior/"blocks.py").read_bytes().replace(
    b"4.33.1,", b"4.35.0,").replace(b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
                                  b"eb6cafb7290e8bd5f2937522d8d804f58f02bafc")
checks = ["RowPrimality", "JoinWindows", *("WindowQ"+str(i) for i in range(13664,17513,4))]
answers = {}
for n, row, oldrow in zip(checks, cur[5:-1], old[5:-1], strict=True):
    assert Path(n+".report").read_text() == row+"\n"
    name, h, obj, status, *reports = row.split()
    assert n == name and status == "replayed" and obj == digest(n+".olean")
    assert [n,h,status,*reports] == oldrow.split()[:2]+oldrow.split()[3:]
    for s in reports:
        q, ax = s.split("=")
        assert q not in answers
        answers[q] = set(ax.split(",")) if ax else set()
        assert answers[q] <= allowed
assert len(answers) == 967
print("965 lower module hashes and 967 declarations match the independently checked source ledger")
built, upstream = expected_base()
built |= {f.stem for _, f in source_rows(here / "sources.sha256")} | {"G41ClosedReadout"}
upstream |= {p.with_suffix(".olean") for _, p in source_rows(here / "additions")}
assert len(built) == 617 and len(upstream) == 155 and not built.intersection(checks)
assert_objects(built | set(checks), upstream)
built.update(checks)
runpy.run_path(str(prior/"join.py"))
join = Path("G41PowerJoin.lean")
assert digest(join) == digest(prior / join)
join.rename("Regenerated.lean")
# Rebuild the public-predicate bridge in this environment as well.
for src in (prior/"G41SloanRows.lean", prior/"G41PowerWindow.lean", prior/"G41PowerFinish.lean",
            here.parent/"h2/G41H2Positions.lean", here/"G41ExactCover.lean", here/"G42Greatest.lean",
            here/"G41Joint.lean", prior/"G41PowerJoin.lean", here/"G41BothEnds.lean"):
    name = src.stem
    assert name not in built
    body = src.read_text()
    for dep in re.findall(r"^import (\S+)", body, re.M):
        assert dep in built or dep.startswith("Mathlib."), (name, dep)
    compile_one(name, body)
    built.add(name)
targets = (here/"joint-targets.txt").read_text().splitlines()
check_targets("G41BothEnds", targets)
# Only the main claims are needed as roots. All 963 primality-block
# proofs are reachable through Power.complete and hence kernel-replayed.
replay("G41BothEnds", targets)
print("PASS both original signed estimates, both H2 endpoints and the extremal list consequence")
