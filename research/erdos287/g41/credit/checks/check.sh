#!/usr/bin/env bash
# Run from the research checkout. The Lean build has its own driver.
set -euo pipefail
cd "$(dirname "$0")/../../.."
here=g41/credit/checks
tmp=$(mktemp -d)
echo "Local run logs in $tmp"
run_exact() {
  local test_name=$1 saved=$2
  shift 2
  bash g27/box.sh python -IB "/src/$here/$test_name.py" "$@" >"$tmp/$test_name.txt" 2>&1
  cmp "$here/$saved.txt" "$tmp/$test_name.txt"
  echo "Matched $saved.txt"
}
run_exact marks marks
run_exact calibrate calibrate
run_exact dual certified
run_exact price price 4 8 16
bash g41/wide.sh - <"$here/refine.py" >"$tmp/refine.out" 2>&1
grep '^dual ' "$tmp/refine.out" >"$tmp/dual.txt"
grep '^size ' "$tmp/refine.out" >"$tmp/refine.txt"
cmp "$here/dual.txt" "$tmp/dual.txt"
cmp "$here/refine.txt" "$tmp/refine.txt"
echo "Matched dual multipliers and solver output"
bash g41/wide.sh - <"$here/rounding.py" >"$tmp/rounding.txt" 2>&1
cmp "$here/rounding.txt" "$tmp/rounding.txt"
echo "Matched both rounding pilots"
