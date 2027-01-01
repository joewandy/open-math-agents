#!/usr/bin/env bash
# Work from the same isolated Lean 4.35 installation as G39.
set -euo pipefail
test "$#" = 1
export L="$1"
[[ "$L" = /* ]]
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
cd "$(dirname "$0")/../../.."
here=g41/formal/tail
host=g39/signed
for input in Closure.lean check.py pinned.json; do
    cmp "$host/tools/$input" "$L/setup/tools/$input"
done
sha256sum --check --strict --status "$here/tools.sha256"
sha256sum --check --strict --status "$here/sources.sha256"
# Source files only. No previous G41 build is visible in this sandbox.
tar -cf - "$here"/{sources.sha256,verify.py,adapt.py,inputs.txt} \
    -T <(cut -c67- "$here/sources.sha256") | \
    bash "$host/readonly.sh" verify bash -ec '
        tar -xf -
        exec python -IBu g41/formal/tail/verify.py
    '
