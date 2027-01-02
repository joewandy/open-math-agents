set -euo pipefail
umask 077
[ "$(id -u)" -ne 0 ]
mode="$1"; shift
[ "$mode" = setup ] || [ "$mode" = math ] || [ "$mode" = verify ]
mem=9663676416
if [ "$mode" = math ]; then mem=12884901888; fi
exec docker run --rm -i --pull never --user "$(id -u):$(id -g)" --name "g39-input-$mode" --network none --read-only --cap-drop ALL --security-opt no-new-privileges --pids-limit 384 --cpus 2 --memory "$mem" --memory-swap "$mem" -e G39_EXPECTED_MEMORY="$mem" --tmpfs /tmp:rw,nosuid,nodev,size=768m,mode=1777 \
--mount "type=bind,src=$L/os,dst=/lean,readonly" --mount "type=bind,src=$L/src,dst=/sources,readonly" --mount "type=bind,src=$L/cache,dst=/cache,readonly" --mount "type=bind,src=$L/build,dst=/work,readonly" --mount "type=bind,src=$L/setup/tools,dst=/tools,readonly" \
-e LEAN_NUM_THREADS=2 -e HOME=/tmp -e MATHLIB_CACHE_DIR=/cache -e LEAN_SYSROOT=/lean -w /work "$LIMG" bash -euc '
test "$(id -u)" != 0
test "$(ls /sys/class/net)" = lo
test "$(awk "/^CapEff/ {print \$2}" /proc/self/status)" = 0000000000000000
test "$(awk "/^NoNewPrivs/ {print \$2}" /proc/self/status)" = 1
test ! -w /usr
test ! -w /sources/erdos
export PATH=/lean/bin:$PATH
echo "sandbox nonroot=$(id -u) net=lo caps=0 nnp=1 readonly-root=yes"
test ! -w /work
test "$(cat /sys/fs/cgroup/memory.max)" = "$G39_EXPECTED_MEMORY"
test "$(cat /sys/fs/cgroup/memory.swap.max)" = 0
test "$(cat /sys/fs/cgroup/cpu.max)" = "200000 100000"
test "$(cat /sys/fs/cgroup/pids.max)" = 384
test "$(awk "/^Seccomp:/ {print \$2}" /proc/self/status)" = 2
export LEAN_PATH="/tmp:/work/root/.lake/build/lib/lean:/work/root/vendor/grh-compact/.lake/build/lib/lean"
for d in /work/root/.lake/packages/*/.lake/build/lib/lean;do LEAN_PATH="$LEAN_PATH:$d";done
cd /tmp
exec "$@"
' task "$@"
