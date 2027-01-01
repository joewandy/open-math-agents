#!/usr/bin/env bash
# First argument is a NEW absolute working directory. An optional second argument
# supplies previous archive files in setup/ and .ltar files in cache/.
set -euo pipefail
umask 022
test "$(id -u)" != 0
test "$#" = 1 || test "$#" = 2
here=$(cd "$(dirname "$0")" && pwd -P)
export L="$1"
[[ "$L" = /* ]]
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
docker image inspect "$LIMG" >/dev/null
mkdir "$L"
mkdir "$L"/{os,build,src,setup,cache}
cd "$L/setup"
if [ "$#" = 2 ]; then
    [[ "$2" = /* ]]
    python3 -IB "$here/archives.py" "$2"
else
    python3 -IB "$here/archives.py"
fi
cp -R "$here/tools" .
cp "$here"/{offline.sh,readonly.sh} "$L/"
tar --zstd --strip-components=1 -xf lean-4.35.0-linux.tar.zst -C "$L/os"
for name in *.tar.gz; do
    dir="$L/src/$(basename "$name" .tar.gz)"
    mkdir "$dir"
    tar --strip-components=1 -xzf "$name" -C "$dir"
done
cd "$L"
echo "686f16ea9809924758b6c366aa7846cfc0d3791b8c7889f30acf121004bb2b80  src/erdos/lake-manifest.json" | sha256sum -c -
bash offline.sh setup bash -euc '
    cp -a /sources/erdos /work/root
    cd /work/root
    mkdir -p .lake/packages
    for d in /sources/*; do
        if [ "$d" != /sources/erdos ]; then cp -a "$d" .lake/packages/; fi
    done
    lake --packages=/tools/override.json --no-cache build Cache.Hashing:olean
    lake --packages=/tools/override.json --no-cache env lean --run /tools/Hashes.lean >/work/hash.out
    python -IB /tools/inputs.py
'
(cd build && sha256sum -c "$here/selections.sha256")
if [ "$#" = 2 ]; then
    cp "$2"/cache/*.ltar cache/
else
    python3 -IB "$here/fetchcache.py"
fi
digest=$(cd cache && LC_ALL=C && export LC_ALL && sha256sum *.ltar | sha256sum | cut -d' ' -f1)
test "$digest" = ae165444baef521fdd1bfb85a5e7f0c7dd9cf8e2f8cabf509c6c27f9b59c8f01
echo "Verified cache digest $digest"
bash offline.sh setup lake --packages=/tools/override.json --no-cache env lean --run /tools/Unpack.lean
bash readonly.sh setup python -IB /tools/check.py
