#!/usr/bin/env bash
# Run from the checkout root. Compare every archived source with this
# revision, in build order, before using any compiled upper objects.
set -euo pipefail
test "$#" = 1
upper=$(realpath -e -- "$1")
here=g41/formal/analytic
prior=g41/formal/tail
for manifest in "$here"/{inspection,tools,base,sources} "$prior"/{tools,sources}; do
    sha256sum --check --strict --status "$manifest.sha256"
done
(cd "$upper" && sha256sum --check --strict --status checked.seal)
mapfile -t files < <(cut -c67- "$here/sources.sha256")
test "${#files[@]}" = 320
sources=("$prior"/{sources.sha256,adapt.py,inputs.txt}
    "$here"/{verify.py,G41ClosedReadout.lean,targets.txt,externals,additions,sources.sha256,upstream.new}
    "${files[@]}")
names=$(tar -tf "$upper/source.tar")
test "$names" = "$(printf '%s\n' "${sources[@]}")"
expected=$(sha256sum -- "${sources[@]}")
actual=$(tar -xf "$upper/source.tar" --to-command='
    h=$(sha256sum) || exit 1
    printf "%s  %s\n" "${h%% *}" "$TAR_FILENAME"
')
if [ "$expected" != "$actual" ]; then
    echo 'Upper build inputs differ from this revision' >&2
    exit 1
fi
grep -Fqx "Sources $(sha256sum "$here/sources.sha256"|cut -c1-64)" "$upper/checked.log"
grep -Fqx 'Fresh kernel replay succeeded for 38 named theorems' "$upper/checked.log"
grep -Fqx 'PASS 617 local modules, 155 additional upstream modules and 38 final targets' "$upper/checked.log"
echo "Matched all ${#sources[@]} archived inputs against the checkout"
(cd "$upper" && sha256sum checked.seal)
