#!/usr/bin/env bash
# Build without the upstream Erdos287, GRH or spectral library trees on LEAN_PATH.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
cd "$root/../.."
export L="${1:?Supply the pinned Lean 4.35 installation}"
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
sha256sum --quiet --strict -c "$root/method/Base.txt"
awk '{print $2}' "$root/method/Base.txt" |
tar -cf - --verbatim-files-from -T - g41/formal/tail/adapt.py -C "$root" \
  method/{source35.py,Base.txt,Mark.lean,PairKernel.lean,PairSplit.lean} \
  score/{Circle,Bridge}.lean reserve/{ReserveChoice,ReserveDivisors,ReserveEndpoints,ReserveAudit,ReserveGroups,ReserveLoss,ReserveQuadratic}.lean |
bash g39/signed/readonly.sh verify bash -euc '
  tar -xf -
  export LEAN_PATH=/tmp
  for d in /work/root/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
  done
  exec python -IBu method/source35.py
'
