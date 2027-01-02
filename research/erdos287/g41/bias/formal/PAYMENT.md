# From the quartic estimate to payment

**Conditional result.** The quartic average and the one-label arithmetic bounds remain hypotheses. The reduction uses the same argument for every score and prime test.

## Weighted groups

[BiasPayment.lean](BiasPayment.lean) imports [BiasQuartic.lean](BiasQuartic.lean) and works over arbitrary finite groups of labels. Each cell is one point and group, with the full nonnegative point weight `w`. A hit earns at least one third in the original label score. Write `C` for the hit count, `U` for the indicator that it is positive, and `Y` for the sum of the original scores in the cell. Define

```text
H = ∑ w C                   O = ∑ w U
N = ∑ w ∑ max(−score,0)     m = (∑ w) / 11
t = H / 11                  Θ = (∑ w U (Y − t)) / H.
```

Assume `H > 0`. In each cell, form `W` by summing the scores of non-hits clipped above at one, dividing by `t` and subtracting `0.665720`. No clipping is used for `Y`, `N` or `Θ`. Lean proves the comparison to the original score and the exact normalization needed by `theta_bound`.

The three arithmetic inputs are

* `(∑ w Y) / H ≤ 0.999132`
* `N / H ≤ 0.0165`
* `∑ (w/11) (Q((C−3)/3,W) − 1) ≤ −0.957132`.

The resulting bound is `Θ ≤ 0.042`. Each hit costs one third and the negative parts cover any losses in its group. Summing this inequality gives `1/3 ≤ O/11 + Θ + N/H`. Hence `O ≥ 18139/6000`.

## G41 sample

[BiasSample.lean](BiasSample.lean) takes `Moment.Sample` and a single score function on natural numbers paying at least one third on primes. It identifies the weighted group totals with the original prime mass, occupied mass, sample mass and sums over all labels. It uses the existing equal payment of `1/C` per hit from [Occupancy.lean](../../credit/formal/Occupancy.lean).

* With `H/11 ≤ 3.194`, `Sample.paid` proves that this payment earns strictly more than `0.086 H` and supplies `Credit.Wins`.
* With `m ≤ 1.00001`, `Sample.forced` proves that it earns strictly more than `3m` and finds two occupied groups at the same argument whose indices differ by 3 through 8. This conclusion needs no upper bound on `H`.

These results give the finite deductions for [the original score](../../credit/Score.md). They do not verify the arithmetic estimates for that score or the expansion into distinct labels.

## Reproduction

From the research checkout with the pinned Lean runtime, run

```sh
bash g41/bias/formal/check-payment.sh
bash g41/bias/formal/check-sample.sh
```

The [first check](payment-checked.txt) compiles the two standalone modules against Mathlib. The [second check](sample-checked.txt) verifies all 93 original input hashes and rebuilds the source modules needed for the G41 connection. Both use the offline non-root worker and the existing Mathlib binaries. The printed declarations have only the three standard axioms.

During development the accounting proof first failed due to the order of expansion of a local definition. The initial sample check also needed simplification under an indicator and an explicit negative-score function. Both were corrected before the recorded checks.
