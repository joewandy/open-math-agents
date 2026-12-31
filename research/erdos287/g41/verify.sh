#!/usr/bin/env bash
# Compare the finite G41 calculations against the supplied text outputs.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -gt 0 && $1 != --quick && $1 != --context ) ]]; then
    echo 'Usage: bash g41/verify.sh [--quick | --context]' >&2
    exit 2
fi
if [[ $(id -u) == 0 ]]; then
    echo 'Run from an unprivileged user account.' >&2
    exit 2
fi
image=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
exec docker run --rm -i --pull=never --network none --read-only --cap-drop ALL \
  --security-opt no-new-privileges --pids-limit 128 --cpus 1 --memory 2g --memory-swap 2g \
  --user "$(id -u):$(id -g)" \
  --tmpfs /tmp:rw,nosuid,nodev,noexec,size=256m,mode=1777 \
  --tmpfs /build:rw,exec,nosuid,nodev,size=64m,mode=1777 \
  --mount "type=bind,src=$PWD,dst=/src,readonly" -e HOME=/tmp \
  "$image" bash -s -- "$@" <<'RUN'
set -euo pipefail
test "$(id -u)" != 0
test "$(cat /sys/fs/cgroup/memory.max)" = 2147483648
test "$(cat /sys/fs/cgroup/cpu.max)" = "100000 100000"
test "$(cat /sys/fs/cgroup/pids.max)" = 128
test "$(ls /sys/class/net)" = lo
grep -Eq "^NoNewPrivs:[[:space:]]+1$" /proc/self/status
grep -Eq "^CapEff:[[:space:]]+0+$" /proc/self/status
grep -Eq "^Seccomp:[[:space:]]+2$" /proc/self/status
for d in / /src; do grep -Eq "^[^ ]+ $d [^ ]+ ro," /proc/mounts; done
cd /build
ulimit -v 850000
g=/src/g41
check() {
    python -IB "$g/$1.py" > actual
    diff -u "$g/$2.txt" actual
    echo "matched ${g#/src/}/$2.txt"
}
mode=${1:-full}
if [[ $mode == --context ]]; then
    g=/src/g39
    for script in assigned bin14 controls identities ledger marks/envelope; do
        check "$script" "$script"
    done
    g=/src/g40
    for script in starts separate controls; do
        check "$script" "$script"
    done
    check finitetest/check finitetest/checked

    g=/src/g35
    for script in verify_switch switch_mass scale; do
        python -IB "$g/$script.py"
    done >summary
    diff -u "$g/result.txt" summary
    echo 'matched g35/result.txt'
    python -IB "$g/build.py"
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined \
        -fno-sanitize-recover=all cells.cpp -o cells
    ./cells <support >1900prices-68-4-20-5.dat 2>actual
    sha256sum 1900prices-68-4-20-5.dat /tmp/b.bin >>actual
    python -IB "$g/audit.py" >>actual
    diff -u "$g/price.txt" actual
    echo 'matched g35/price.txt'
    exit 0
fi

python -IB "$g/bounds.py"
check scale scale
check assign/algebra assign/algebra
check spectral/ledger spectral/exponents
check checks/phases checks/phases
check spectral/check_count spectral/tuples
if [[ $mode == --quick ]]; then exit 0; fi

check reverse/verify reverse/verified
d=$g/assign
python -IB "$d/input.py" >rows
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined \
    -fno-sanitize-recover=all "$d/trace.cpp" -o levels
./levels <rows >trace
sha256sum /tmp/levels.bin >>trace
cat trace
# Both integrations deliberately use the same table and level sequence.
for pair in assign/replay:assign/full second/price:second/checked; do
    cat trace >actual
    python -IB "$g/${pair%:*}.py" >>actual
    reference=${pair#*:}.txt
    diff -u "$g/$reference" actual
    tail -1 actual
    echo "matched $reference"
done
RUN
