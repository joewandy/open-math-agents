#!/usr/bin/env bash
# Isolated Lean 4.33.1 runner for the G41b source checks.
set -euo pipefail
cd "$(dirname "$0")/.."
lean=$(realpath -e "$G41B_LEAN_ROOT")
lake=$(realpath -e "$G41B_LAKE_ROOT")
test -x "$lean/bin/lean"
test -d "$lake/packages/mathlib/.lake/build/lib/lean"
image=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
[[ "$(id -u)" != 0 && $# -gt 0 ]]
exec docker run --rm -i --pull=never --network none --read-only --cap-drop ALL \
  --security-opt no-new-privileges --pids-limit 128 --cpus 2 --memory 8g --memory-swap 8g \
  --user "$(id -u):$(id -g)" --tmpfs /tmp:rw,nosuid,nodev,size=1536m,mode=1777 \
  --mount "type=bind,src=$lean,dst=/lean,readonly" \
  --mount "type=bind,src=$lake,dst=/lake,readonly" \
  --mount "type=bind,src=$PWD/lean,dst=/src/lean,readonly" \
  --mount "type=bind,src=$PWD/g32,dst=/src/g32,readonly" \
  --mount "type=bind,src=$PWD/g33,dst=/src/g33,readonly" \
  --mount "type=bind,src=$PWD/g41,dst=/src/g41,readonly" \
  -e HOME=/tmp -e LEAN_NUM_THREADS=2 -e PYTHONDONTWRITEBYTECODE=1 "$image" \
  bash -eu -o pipefail -c '
    test "$(id -u)" != 0
    test "$(cat /sys/fs/cgroup/memory.max)" = 8589934592
    test "$(cat /sys/fs/cgroup/cpu.max)" = "200000 100000"
    test "$(cat /sys/fs/cgroup/pids.max)" = 128
    test "$(ls /sys/class/net)" = lo
    grep -Eq "^NoNewPrivs:[[:space:]]+1$" /proc/self/status
    grep -Eq "^CapEff:[[:space:]]+0+$" /proc/self/status
    grep -Eq "^Seccomp:[[:space:]]+2$" /proc/self/status
    for d in / /src/lean /src/g32 /src/g33 /src/g41 /lean /lake; do grep -Eq "^[^ ]+ $d [^ ]+ ro," /proc/mounts; done
    cd /tmp
    export PATH="/lean/bin:$PATH" LEAN_PATH="/tmp:/lake/build/lib/lean"
    for pkg in /lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$pkg"; done
    lean --version | grep -q "version 4.33.1,"
    exec "$@"
  ' pilot "$@"
