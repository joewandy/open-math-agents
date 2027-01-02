#!/usr/bin/env bash
# Run from the research checkout. The proof files sit beside this script.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
test -f g27/box.sh
tar -cf - -C g41/bias/formal BiasQuartic.lean -C "$here" BiasPayment.lean |
bash g27/box.sh bash -euc '
  tar -xf -
  lean --version
  sha256sum BiasQuartic.lean BiasPayment.lean
  for name in BiasQuartic BiasPayment; do
    lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
  done
'
