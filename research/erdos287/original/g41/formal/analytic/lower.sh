#!/usr/bin/env bash
# Regenerate every lower block under the same 4.35 kernel as the upper proof.
set -euo pipefail
umask 077
test "$#" = 3
export L="$1"
[[ "$L" = /* && "$2" = /* && "$3" = /* ]]
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
cd "$(dirname "$0")/../../.."
out=$(realpath -m -- "$3")
case "$out/" in "$PWD/"*) echo "Use an unused private directory outside this checkout" >&2; exit 2;; esac
mkdir -- "$out"
here=g41/formal/analytic
prior=g41/formal/powers
host="$PWD/g39/signed"
for input in Closure.lean check.py pinned.json; do
    cmp "$host/tools/$input" "$L/setup/tools/$input"
done
sha256sum --strict --check --status "$here/lower.sha256"
cp -- "$2" "$out/proof.tar.gz"
cp "$prior"/{blocks.py,JoinWindows.lean,windows.txt} "$out"
cd "$out"
echo '11a6d0698229197f8db6ac7508f71a877920f03b09315e5c8a7b9a08dbe13315  proof.tar.gz' | sha256sum -c -
sed -i 's/4\.33\.1,/4.35.0,/;s/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/' blocks.py
tar -cf - JoinWindows.lean blocks.py proof.tar.gz |
  bash "$host/readonly.sh" math bash -euc '
    tar -xf -
    python -IB /tools/check.py >&2
    exec python -IBu blocks.py
  ' >windows.raw 2>windows.log
head -n1 windows.raw | grep -Ex 'sandbox nonroot=[1-9][0-9]* net=lo caps=0 nnp=1 readonly-root=yes' >windows.guard
tail -n+2 windows.raw >windows.tar
test "$(tar -tf windows.tar | wc -l)" = 1931
tar -xOf windows.tar windows.txt >windows35.txt
grep -Fx 'PASS 3850 rows from 241 inputs, 965 fresh builds and 965 kernel replays' windows35.txt
# All local sources and their per-declaration axiom sets must agree.
cmp <(sed -n '6,970p' windows35.txt | cut -d' ' -f1-2,4-) <(sed -n '6,970p' windows.txt | cut -d' ' -f1-2,4-)
sha256sum windows.tar windows.log windows.guard windows35.txt blocks.py >windows.seal
cat windows.guard
