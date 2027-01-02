#!/usr/bin/env bash
set -euo pipefail
test "$#" = 4
root=$(cd "$(dirname "$0")" && pwd)
cd "$1"
export L="$2" LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
pin=$3/pin.Q69
bridge=$4
method=$root/../method
if docker ps --format '{{.Names}}' | grep -qx g39-input-verify; then
    echo "G39 verification slot in use"
    exit 2
fi
(cd "$3" && echo "ab737750027e18de4c623c58e2f61cb9f501e6d44e8ff033557bd8a9cb640290  pin.Q69" | sha256sum -c -)
(cd "$bridge" && sha256sum Circle.lean Bridge.lean)
(cd "$method" && sha256sum PairKernel.lean PairSplit.lean Mark.lean)
(cd "$root" && sha256sum Modules.txt Reserve*.lean)
{ cat "$pin"; tar -C "$bridge" -cf - Circle.lean Bridge.lean \
    -C "$method" PairKernel.lean PairSplit.lean Mark.lean \
    -C "$root" Modules.txt ReserveDivisors.lean ReserveEndpoints.lean \
    ReserveQuadratic.lean ReserveChoice.lean ReserveLoss.lean ReserveGroups.lean ReserveAudit.lean; } |
bash g39/signed/readonly.sh verify bash -euc '
set -o pipefail
head -c "$1" > pin
tar -xf -
tar -xf pin -T Modules.txt
export LEAN_PATH=/tmp
for d in /work/root/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$d"
done
lean --version
# The companion score files use 4.33 spelling for three lemmas.
sed -i -e "s/\\<if_neg\\>/ite_eq_right/g" -e "s/\\<if_true\\>/ite_true/g" \
    -e "s/\\<if_pos\\>/ite_eq_left/g" Circle.lean Bridge.lean
sed -i "s/^import Mathlib.Data.Real.Basic$/import Mathlib.Basic.Real.Basic/" Mark.lean
sed -i "s/^import Mathlib.Data.Complex.Basic$/import Mathlib.Basic.Complex.Basic/" ReserveQuadratic.lean
for mod in ReserveDivisors ReserveEndpoints ReserveQuadratic ReserveChoice Circle PairKernel ReserveLoss Bridge PairSplit ReserveGroups Mark; do
    echo "Checking $mod"
    lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -j1 -DwarningAsError=true --run ReserveAudit.lean
' _ "$(stat -c%s "$pin")"
