#!/usr/bin/env bash
# Check only the spectral gap step and physical normalization.
set -euo pipefail
test "$#" = 1
export L="$1"
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
[[ "$L" = /* ]]
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$L"
for file in "$here"/tools/{Closure,KimGap,Physical}.lean; do
    cmp "$file" "setup/tools/$(basename "$file")"
done
bash "$here/offline.sh" setup lake --packages=/tools/override.json --no-cache --fail-fast build \
    Erdos287.SpectralGap.FullBand.SpectralAction:olean \
    Erdos287.TauCetiPort.Smooth.ClassicalEquation:olean \
    Erdos287.SpectralProbe.SingleExchange.Support:olean \
    Erdos287.DIPoisson.Block:olean Erdos287.DICutoff.Fourier:olean \
    Erdos287.DIZeroFrequency.Ramanujan:olean
bash "$here/readonly.sh" verify python -IB /tools/check.py
bash "$here/readonly.sh" verify bash -euc '
    cp /tools/{Physical,KimGap}.lean .
    for m in Physical KimGap; do
        lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
        leanchecker -v "$m"
    done
    lean -j1 -DwarningAsError=true --run /tools/Closure.lean Physical \
        Gap287.Signed.{complete,summable,zero,properties,decay}
    lean -j1 -DwarningAsError=true --run /tools/Closure.lean KimGap \
        Gap287.{edge_eq,eigen_zero,no_band,radial_gap}
'
