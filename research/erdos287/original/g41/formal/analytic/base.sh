#!/usr/bin/env bash
# First stage of the clean replay. Builds and independently checks the
# previous G41 layer, then fills the missing upstream libraries from source.
set -euo pipefail
umask 077
test "$#" = 2
export L="$1"
[[ "$L" = /* && "$2" = /* ]]
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
cd "$(dirname "$0")/../../.."
out=$(realpath -m -- "$2")
case "$out/" in "$PWD/"*) echo "Use an unused private directory outside this checkout" >&2; exit 2;; esac
mkdir -- "$out"
here=g41/formal/analytic
prior=g41/formal/tail
host=g39/signed
for input in Closure.lean check.py pinned.json; do
    cmp "$host/tools/$input" "$L/setup/tools/$input"
done
sha256sum --check --strict --status "$prior/tools.sha256"
sha256sum --check --strict --status "$prior/sources.sha256"
sha256sum --check --strict --status "$here/base.sha256"
tar -cf - "$prior"/{sources.sha256,verify.py,adapt.py,inputs.txt} \
    "$here"/{upstream.all,upstream.new,upstream.py} \
    -T <(cut -c67- "$prior/sources.sha256") |
  bash "$host/readonly.sh" verify bash -euc '
    tar -xf -
    python -IBu g41/formal/tail/verify.py >&2
    python -IBu g41/formal/analytic/upstream.py >&2
    exec tar -cf - -T base.outputs
  ' >"$out/base.raw" 2>"$out/base.log"
cd "$out"
head -n1 base.raw | grep -Ex 'sandbox nonroot=[1-9][0-9]* net=lo caps=0 nnp=1 readonly-root=yes' >base.guard
tail -n+2 base.raw >base.tar
test "$(tar -tf base.tar | wc -l)" = 449
grep -Fx 'Fresh kernel replay succeeded for 47 named theorems' base.log
grep -Fx 'PASS 296 original modules and 153 new upstream modules' base.log
sha256sum base.tar base.log base.guard >base.seal
cat base.guard
