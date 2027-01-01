#!/usr/bin/env bash
# Check each important target individually in a fresh sandbox.
set -euo pipefail
umask 077
test "$#" = 2
export L="$1"
[[ "$L" = /* && "$2" = /* ]]
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
cd "$(dirname "$0")/../../.."
upper=$(realpath -e -- "$2")
bash g41/formal/analytic/inspect.sh "$upper"
here=g41/formal/analytic
sha256sum --check --strict --status "$here/tools.sha256"
sha256sum --check --strict --status "$here/base.sha256"
{ cat "$upper/checked.tar"; tar -cf - "$here/Paths.lean"; } |
  bash g39/signed/readonly.sh verify bash -euc '
    set -o pipefail
    head -c "$1"|tar -xf -
    tar -xf -
    cp -as /work/root/.lake/build/lib/lean/Erdos287/. Erdos287/
    exec lean -j1 -DwarningAsError=true --run g41/formal/analytic/Paths.lean
  ' stage "$(stat -c%s "$upper/checked.tar")"
