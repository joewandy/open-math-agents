#!/usr/bin/env bash
# Run from the research checkout. Recompile the required G41 source files.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
test -f g27/box.sh
sha256sum --strict --quiet -c g41/alternate/method/Base.txt
tar -cf - -C g41/alternate/method Base.txt source.py \
  -C "$PWD/g41/alternate/score" Circle.lean Bridge.lean \
  -C "$PWD/g41/credit/formal" G41Credit.lean Occupancy.lean \
  -C "$PWD/g41/bias/formal" BiasQuartic.lean BiasPayment.lean BiasSample.lean BiasDeletion.lean \
  -C "$here" BiasDeletionSample.lean |
bash g27/box.sh bash -euc '
  exec 2>&1
  tar -xf -
  sha256sum source.py *.lean
  python -IB - base <<"PY"
from pathlib import Path
import re, runpy

base = runpy.run_path("source.py")
new = {p.stem: p.read_text() for p in Path(".").glob("*.lean")}
pool = {**base["files"], **new}
pending, needed = ["BiasDeletionSample"], {}
while pending:
    name = pending.pop()
    if name in needed:
        continue
    src = needed[name] = pool[name]
    pending.extend(n for n in re.findall(r"^import\s+(\S+)", src, re.M) if n in pool)
assert set(new) <= set(needed)
for name in base["order"](needed, {}):
    base["compile_file"](name, needed[name], name in new)
print("Compiled", len(needed), "modules from source including the conditional deletion argument.")
PY
'
