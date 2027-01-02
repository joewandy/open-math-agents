#!/usr/bin/env bash
# Fresh compilation and per-theorem dependency checks in the offline Lean worker.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd -P)
cd "$root/../../.."
sha256sum --quiet --strict -c g41/alternate/method/Base.txt
prior=(Switching.lean DirectTest.lean TightRate.lean TightTest.lean Dispersion.lean SignedTest.lean Composite.lean CompositeMoment.lean DirectGap.lean)
proofs=(PairProduct.lean PairBounds.lean PairSample.lean PairGain.lean)
tar -C g41/alternate/method -cf - Base.txt source.py \
  -C "$root/../../alternate/score" Circle.lean Bridge.lean \
  -C "$root/../../credit/formal" G41Credit.lean Occupancy.lean \
  -C "$root/../../direct/formal" "${prior[@]}" \
  -C "$root" "${proofs[@]}" PairAudit.lean |
bash g27/box.sh bash -euc '
  exec 2>&1
  tar -xf -
  LC_ALL=C sha256sum Base.txt source.py *.lean
  python -IB - base <<"PY"
from pathlib import Path
import re, runpy

base = runpy.run_path("source.py")
new = {p.stem: p.read_text() for p in sorted(Path(".").glob("*.lean")) if p.stem != "PairAudit"}
pool = {**base["files"], **new}
pending, needed = ["PairGain"], {}
while pending:
    name = pending.pop()
    if name in needed:
        continue
    src = needed[name] = pool[name]
    pending.extend(n for n in re.findall(r"^import\s+(\S+)", src, re.M) if n in pool)
assert set(new) <= set(needed)
for name in base["order"](needed, {}):
    base["compile_file"](name, needed[name], name in new)
print("Compiled", len(needed), "modules from source including the exact ordered pair identities and conditional separation tests.")
PY
  lean -j1 -DwarningAsError=true --run PairAudit.lean
'
