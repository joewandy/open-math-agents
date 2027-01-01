#!/usr/bin/env bash
# Run inside the read-only sandbox, in a private tmpfs.
set -euo pipefail
test "$(id -u)" != 0 && test "$PWD" = /tmp
lean --version
printf 'axiom externalInput : True\ntheorem usesExternalInput : True := externalInput\n' > Guard.lean
lean -j1 -o Guard.olean Guard.lean
if lean -j1 -DwarningAsError=true --run /tools/Closure.lean Guard usesExternalInput > guard.log 2>&1; then
    echo 'Guard accepted an unauthorized axiom'
    exit 1
fi
grep -Fq 'unexpected axiom externalInput' guard.log || { cat guard.log; exit 1; }
echo 'Guard rejected an extra axiom in the proof of a true statement'
for m in Physical KimGap SignedInput AverageInput Assemble Complete; do
    cp "/tools/$m.lean" .
    lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker -v "$m"
done
leanchecker -v Erdos287.ClassicalDI.CorrectedBound.ClassicalSource
lean -j1 -DwarningAsError=true --run /tools/Closure.lean Complete \
    Gap287.Signed.{complete,summable,zero,properties,decay} \
    Erdos287.ClassicalDI.CorrectedBound.physical_signed_classical_square \
    Gap287.Signed.{term_eq,block_eq,signed_estimate} \
    Gap287.{edge_eq,eigen_zero,no_band,radial_gap} \
    Gap287.Signed.{averaged_source,averaged_estimate,original_eq,in_range,assemble} \
    Gap287.Signed.{complete_classical,complete_averaged}
