#!/usr/bin/env bash
# Link the two upper tails after a successful clean base stage.
set -euo pipefail
umask 077
test "$#" = 3
export L="$1"
[[ "$L" = /* && "$2" = /* && "$3" = /* ]]
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
cd "$(dirname "$0")/../../.."
base=$(realpath -e -- "$2")
out=$(realpath -m -- "$3")
case "$out/" in "$PWD/"*) echo "Use an unused directory outside the checkout" >&2; exit 2;; esac
mkdir -- "$out"
here=g41/formal/analytic
prior=g41/formal/tail
host=g39/signed
for input in Closure.lean check.py pinned.json; do
    cmp "$host/tools/$input" "$L/setup/tools/$input"
done
sha256sum --check --strict --status "$here/tools.sha256"
sha256sum --check --strict --status "$here/base.sha256"
sha256sum --check --strict --status "$here/sources.sha256"
sha256sum --check --strict --status "$prior/tools.sha256"
sha256sum --check --strict --status "$prior/sources.sha256"
(cd "$base" && sha256sum --check --strict --status base.seal)
grep -Fx 'PASS 296 original modules and 153 new upstream modules' "$base/base.log"
tar -cf "$out/source.tar" "$prior"/{sources.sha256,adapt.py,inputs.txt} \
    "$here"/{verify.py,G41ClosedReadout.lean,targets.txt,externals,additions,sources.sha256,upstream.new} \
    -T <(cut -c67- "$here/sources.sha256")
cat "$base/base.tar" "$out/source.tar" |
  bash "$host/readonly.sh" verify bash -euc '
    set -o pipefail
    head -c "$1" | tar -xf -
    tar -xf -
    python -IBu g41/formal/analytic/verify.py >&2
    exec tar -cf - -T checked.outputs
  ' stage "$(stat -c%s "$base/base.tar")" >"$out/checked.raw" 2>"$out/checked.log"
cd "$out"
head -n1 checked.raw | grep -Ex 'sandbox nonroot=[1-9][0-9]* net=lo caps=0 nnp=1 readonly-root=yes' >checked.guard
tail -n+2 checked.raw >checked.tar
test "$(tar -tf checked.tar | wc -l)" = 772
grep -Fx 'Fresh kernel replay succeeded for 38 named theorems' checked.log
grep -Fx 'PASS 617 local modules, 155 additional upstream modules and 38 final targets' checked.log
sha256sum checked.tar checked.log checked.guard source.tar >checked.seal
cat checked.guard
