#!/usr/bin/env bash
# Run from the research checkout with the pinned Lean runtime.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
tar -cf - -C "$here" BiasProxy.lean | bash g27/box.sh bash -euc '
  exec 2>&1
  tar -xf -
  sha256sum BiasProxy.lean
  lean --version
  lean -j1 -DwarningAsError=true -o BiasProxy.olean BiasProxy.lean
'
