#!/usr/bin/env bash
# Run from the research checkout with the pinned Lean runtime provisioned.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd -P)
cd "$root/../../.."
sha256sum g41/bias/formal/BiasQuartic.lean
tar -C "$root" -cf - BiasQuartic.lean | bash g27/box.sh bash -euc '
  tar -xf -
  lean --version
  lean -j1 -DwarningAsError=true -o BiasQuartic.olean BiasQuartic.lean
'
