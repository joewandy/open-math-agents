#!/usr/bin/env bash
# Argument is the absolute directory previously provisioned with prepare.sh.
set -euo pipefail
test "$#" = 1
export L="$1"
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
[[ "$L" = /* ]]
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$L"
for file in "$here"/tools/*; do
    cmp "$file" "setup/tools/$(basename "$file")"
done
bash "$here/offline.sh" math lake --packages=/tools/override.json --no-cache --fail-fast build \
    Erdos287.ClassicalDI.CorrectedBound.ClassicalSource:olean \
    Erdos287.ClassicalDI.CorrectedBound.CutoffTrim:olean \
    Erdos287.ClassicalDI.CorrectedBound.Zero:olean
bash "$here/readonly.sh" math python -IB /tools/check.py
bash "$here/readonly.sh" math bash /tools/verify.sh
