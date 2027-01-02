#!/usr/bin/env bash
# Run from the research checkout with the pinned Lean runtime.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
tar -cf - -C "$here" BiasDeletion.lean | bash g27/box.sh bash -euc '
  tar -xf -
  sha256sum BiasDeletion.lean
  lean --version
  lean -j1 -DwarningAsError=true -o BiasDeletion.olean BiasDeletion.lean
'
