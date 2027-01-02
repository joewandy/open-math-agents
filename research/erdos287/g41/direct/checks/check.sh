#!/usr/bin/env bash
# From the research checkout. The two worker wrappers enforce resource and network limits.
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=g41/direct
for item in projection/check four/four four/pilot checks/coupled checks/pair checks/independent; do
    bash g41/wide.sh - < "$root/$item.py" | cmp - "$root/$item.txt"
    printf '%s matched\n' "$item"
done
bash g41/wide.sh - < "$root/model/calibrate.py" | cmp - "$root/model/checked.txt"
printf 'model/calibrate matched\n'
bash g41/wide.sh - < "$root/model/fit.py" | cmp - "$root/model/witness.json"
printf 'model/fit reproduced witness\n'
bash g41/wide.sh - < "$root/checks/search.py" |
    cmp - <(cat "$root/checks/search.txt"; printf 'coeff '; cat "$root/checks/marks.json")
printf 'checks/search reproduced coefficients and log\n'
bash g41/wide.sh - < "$root/checks/pilots.py" | cmp - "$root/checks/pilots.txt"
printf 'checks/pilots matched\n'
bash "$root/formal/check.sh" | cmp - "$root/formal/checked.txt"
printf 'conditional Lean check matched with 39 modules rebuilt\n'
bash g41/wide.sh - < "$root/model/consequences.py" | cmp - "$root/model/consequences.txt"
printf 'model/consequences matched\n'
