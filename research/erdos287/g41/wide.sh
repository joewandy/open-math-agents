#!/usr/bin/env bash
# Read-only project sources, private temporary output and a pinned Python image.
set -euo pipefail
cd "$(dirname "$0")/.."
image=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
if [[ -n "${G41B_PYTHON_IMAGE:-}" ]]; then
    [[ "$G41B_PYTHON_IMAGE" =~ ^sha256:[0-9a-f]{64}$ ]] || exit 2
    image="$G41B_PYTHON_IMAGE"
fi
test "$(id -u)" -gt 0
test "$#" -gt 0
exec docker run --rm -i --pull=never --network none --read-only --cap-drop ALL \
 --security-opt no-new-privileges --pids-limit 64 --cpus 1 --memory 5g --memory-swap 5g \
 --user "$(id -u):$(id -g)" --tmpfs /tmp:rw,nosuid,nodev,size=256m,mode=1777 \
 --mount "type=bind,src=$PWD/g41,dst=/src/g41,readonly" \
 --workdir /tmp --entrypoint /bin/sh -e HOME=/tmp -e OPENBLAS_NUM_THREADS=1 -e OMP_NUM_THREADS=1 \
 "$image" -eu -c '
   test "$(id -u)" -gt 0
   test "$(ls /sys/class/net)" = lo
   test "$(cat /sys/fs/cgroup/memory.max)" = 5368709120
   test "$(cat /sys/fs/cgroup/cpu.max)" = "100000 100000"
   test "$(cat /sys/fs/cgroup/pids.max)" = 64
   grep -Eq "^CapEff:[[:space:]]+0+$" /proc/self/status
   grep -Eq "^Seccomp:[[:space:]]+2$" /proc/self/status
   grep -Eq "^NoNewPrivs:[[:space:]]+1$" /proc/self/status
   for f in / /src/g41; do grep -Eq "^[^ ]+ $f [^ ]+ ro," /proc/mounts; done
   exec python -IB "$@"
 ' sandbox "$@"
