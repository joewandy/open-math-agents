# A quartic bound for empty groups

[BiasQuartic.lean](BiasQuartic.lean) proves the pointwise inequality for **every** natural count `C` and every real `W`. Set `x = (C−3)/3`. The theorem `Q_eq` gives the fifteen coefficients of `Q` and separates the exact lift `(1+x⁴)/10⁶`. The theorem `pointwise` gives

```text
Q(x,W) ≥ 1 − 0.665720 − W     if C = 0
Q(x,W) ≥ 0                    if C > 0.
```

For counts zero through nine the proof checks ten quartics in `W`. For all remaining counts, write `W = x y` and use the Bernstein basis at `(7/3)/x`. After multiplication by `x⁴`, its five basis functions are nonnegative multiples of powers of `x − 7/3`. Lean checks the polynomial identity and the five coefficient quartics in `y`. The lemma `gram` completes two squares and checks each numerical witness by exact rational arithmetic. No finite cutoff on `W` or upper bound on `C` is required.

## Conditional application

For [the score in equation (1)](../../credit/Score.md), take one index per point and group, weight `w` equal to the point weight divided by eleven, unscaled group score `Y` and scale `t = H/11` for positive prime mass `H`. At empty groups assume `W + 0.665720 ≤ Y/t`. Under nonnegative weights, `theta_le` proves

```text
Θ = ∑ w 1[C > 0] (Y/t − 1) ≤ ∑ w (Y/t + Q(x,W) − 1).
```

Thus `theta_bound` yields `Θ ≤ 0.042` if both of the following hold.

* `∑ w (Y/t) ≤ 0.999132`
* `∑ w (Q(x,W) − 1) ≤ −0.957132`

The weights need no exact normalization. These are hypotheses. The proof here supplies neither an arithmetic estimate for those sums nor a construction of the clipped scores on the G41 sample.

## Verification

From the research checkout with its pinned Lean runtime, run

```sh
bash g41/bias/formal/check.sh
```

[The successful run](checked.txt) used the verified non-root offline worker and Lean 4.33.1 with warnings treated as errors. The module imports only Mathlib. The four printed declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The checker uses the existing Mathlib binaries.

The first development build failed when a conversion in the empty case left an equality between order instances. An explicit calculation now proves the polynomial equality directly.

[The payment and separation bridge](PAYMENT.md) applies the result to the G41 sample. [A separate deletion theorem](DELETION.md) gives a simpler condition involving the other labels of the group.
