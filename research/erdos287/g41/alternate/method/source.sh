#!/usr/bin/env bash
# Rebuild the conditional calculation from the local sources with Lean 4.33.1.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
source_root=$(cd "$root/../.." && pwd -P)
cd "$source_root"
test -f g27/box.sh
test -f "$root/method/Base.txt"
tar -C "$root/method" -cf - Base.txt source.py \
    -C "$root" score/{Circle,Bridge}.lean method/{Mark,PairKernel,PairSplit}.lean \
    reserve/{ReserveChoice,ReserveDivisors,ReserveEndpoints,ReserveAudit,ReserveGroups,ReserveLoss,ReserveQuadratic}.lean |
bash g27/box.sh bash -euc '
  tar -xf -
  python -IB source.py clean
  lean -j1 -DwarningAsError=true --run reserve/ReserveAudit.lean
'
