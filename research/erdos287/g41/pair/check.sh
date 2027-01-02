#!/usr/bin/env bash
# The optional polynomial searches do not enter these checks.
set -euo pipefail
cd "$(dirname "$0")/../.."
replay() {
  local path="g41/pair/$1" out="g41/pair/$2"
  bash g41/wide.sh - <"$path.py" | cmp - "$out.txt"
  printf 'Matched %s\n' "$out.txt"
}
replay projection/bound projection/bound
replay signed/contrast signed/contrast
replay signed/pilot signed/pilot
replay signed/envelope signed/envelope
replay shift/check shift/check
replay switch/verify switch/checked
bash g41/pair/formal/check.sh | cmp - g41/pair/formal/checked.txt
printf 'Matched the fresh Lean build and dependency checks\n'
