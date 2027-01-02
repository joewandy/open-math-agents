#!/usr/bin/env bash
# Check the original source manifest and compile just the required closure,
# the scoring and geometry files, and this proof in a fresh offline worker.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd -P)
cd "$root/../../.."
sha256sum --quiet --strict -c g41/alternate/method/Base.txt
sha256sum g41/alternate/method/{Base.txt,source.py} g41/alternate/score/{Circle,Bridge}.lean \
  g41/credit/formal/{G41Credit,Occupancy,CreditAudit}.lean
tar -C g41/alternate/method -cf - Base.txt source.py \
  -C "$root/../../alternate/score" Circle.lean Bridge.lean \
  -C "$root" G41Credit.lean Occupancy.lean CreditAudit.lean |
bash g27/box.sh bash -euc '
  tar -xf -
  python -IB - base <<"PY"
from pathlib import Path
import re, runpy
base = runpy.run_path("source.py")
inputs = base["files"]
new = {n: Path(n+".lean").read_text() for n in ["Circle", "Bridge", "G41Credit", "Occupancy"]}
pool = {**inputs, **new}
needed = {}
pending = ["Occupancy"]
while pending:
    name = pending.pop()
    if name in needed:
        continue
    source = needed[name] = pool[name]
    pending.extend(p for p in re.findall(r"^import\s+(\S+)", source, re.M) if p in pool)
assert set(new) <= set(needed)
for name in base["order"](needed, {}):
    base["compile_file"](name, needed[name], name in new)
print("Compiled", len(needed), "modules from source including the conditional credit proof and occupancy identities.")
PY
  lean -j1 -DwarningAsError=true --run CreditAudit.lean
'
