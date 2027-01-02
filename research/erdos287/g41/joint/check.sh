#!/usr/bin/env bash
# Reproduce the G41b joint checks in the repository's two pinned workers.
set -euo pipefail
cd "$(dirname "$0")/../.."
for file in tests/geometry tests/sign tests/model shift/check profiles/check; do
  out="$file"
  if [[ "$file" == profiles/check ]]; then out=profiles/checked; fi
  bash g41/wide.sh - < "g41/joint/$file.py" | cmp - "g41/joint/$out.txt"
  echo "Matched $out.txt"
done
bash g41/joint/formal/check.sh | cmp - g41/joint/formal/checked.txt
echo "Matched formal/checked.txt"
