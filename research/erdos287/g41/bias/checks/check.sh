#!/usr/bin/env bash
# Compare finite arithmetic and the conditional Lean proof with the saved outputs.
set -euo pipefail
cd "$(dirname "$0")/../../.."
here=g41/bias/checks
for name in fixed mask marginal switch square_volume square_cost envelope quartic order deletion baseline partners crossing compatible pivot proxy tilt; do
    args=()
    if [[ $name == square_cost ]]; then args=(64 .24 .245 .25 .255); fi
    bash g41/wide.sh - "${args[@]}" <"$here/$name.py" | cmp - "$here/$name.txt"
    printf '%s matched\n' "$name"
done
bash g41/bias/formal/check.sh | cmp - g41/bias/formal/checked.txt
printf 'BiasQuartic.lean matched\n'
bash g41/bias/formal/check-deletion.sh | cmp - g41/bias/formal/deletion-checked.txt
printf 'BiasDeletion.lean matched\n'
bash g41/bias/formal/check-payment.sh | cmp - g41/bias/formal/payment-checked.txt
printf 'BiasPayment.lean matched\n'
bash g41/bias/formal/check-sample.sh | cmp - g41/bias/formal/sample-checked.txt
printf 'BiasSample.lean matched with 33 modules rebuilt\n'
bash g41/bias/formal/check-deletion-sample.sh | cmp - g41/bias/formal/deletion-sample-checked.txt
printf 'BiasDeletionSample.lean matched with 35 modules rebuilt\n'
bash g41/bias/formal/check-pivot.sh | cmp - g41/bias/formal/pivot-checked.txt
printf 'BiasPivot.lean matched with 35 modules rebuilt\n'
bash g41/bias/formal/check-proxy.sh | cmp - g41/bias/formal/proxy-checked.txt
printf 'BiasProxy.lean matched\n'
