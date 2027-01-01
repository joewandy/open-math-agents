#!/usr/bin/env bash
# Use only the sealed archives produced by the paired clean stages.
set -euo pipefail
umask 077
test "$#" = 4
export L="$1"
[[ "$L" = /* && "$2" = /* && "$3" = /* && "$4" = /* ]]
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
cd "$(dirname "$0")/../../.."
upper=$(realpath -e -- "$2")
lower=$(realpath -e -- "$3")
out=$(realpath -m -- "$4")
case "$out/" in "$PWD/"*) echo "Use an unused directory outside the checkout" >&2; exit 2;; esac
mkdir -- "$out"
here=g41/formal/analytic
tail=g41/formal/tail
prior=g41/formal/powers
host=g39/signed
for input in Closure.lean check.py pinned.json; do
    cmp "$host/tools/$input" "$L/setup/tools/$input"
done
for manifest in "$here"/{joint,tools,base,lower,sources} "$tail"/{tools,sources}; do
    sha256sum --check --strict --status "$manifest.sha256"
done
bash g41/formal/analytic/inspect.sh "$upper"
(cd "$lower" && sha256sum --check --strict --status windows.seal && sha256sum windows.seal)
grep -Fx 'PASS 617 local modules, 155 additional upstream modules and 38 final targets' "$upper/checked.log"
grep -Fx 'PASS 3850 rows from 241 inputs, 965 fresh builds and 965 kernel replays' "$lower/windows35.txt"
tar -cf "$out/code.tar" "$tail"/{sources.sha256,adapt.py,inputs.txt} \
    "$here"/{verify.py,sources.sha256,upstream.new,additions,join.py,joint-targets.txt} \
    "$here"/{G41ExactCover,G42Greatest,G41Joint,G41BothEnds}.lean g41/formal/h2/G41H2Positions.lean \
    "$prior"/{blocks.py,windows.txt,join.py,G41SloanRows.lean,G41PowerWindow.lean,G41PowerFinish.lean,G41PowerJoin.lean} \
    -C "$lower" blocks.py
cat "$upper/checked.tar" "$lower/windows.tar" "$out/code.tar" |
  bash "$host/readonly.sh" math bash -euc '
    set -o pipefail
    head -c "$1" | tar -xf -
    head -c "$2" | tar -xf -
    tar -xf -
    exec python -IBu g41/formal/analytic/join.py
  ' stage "$(stat -c%s "$upper/checked.tar")" "$(stat -c%s "$lower/windows.tar")" >"$out/joint.log" 2>&1
cd "$out"
grep -Fx 'Fresh kernel replay succeeded for 33 named theorems' joint.log
grep -Fx 'PASS both original signed estimates, both H2 endpoints and the extremal list consequence' joint.log
