# Weighted upper bound from proxy scores

[BiasProxy.lean](BiasProxy.lean) proves **Θ ≤ 0.275368** from the component moment bounds below. This exceeds the target 0.042. The proof makes no assumption of independence or a model for the joint distribution. The arithmetic estimates supplying its inputs remain paper results.

Write `E` for a finite sum with nonnegative weights. Let `m = E[1]`, `C` be the natural prime count in each group, `t = E[C]`, `U = 1[C > 0]` and `V = 1 − U`. The actual score `A = Y/t` and the proxy `G = B/t` are already normalized. Let `μ = E[A]` and `Θ = E[U(A−1)]`.

## The comparison

Lean checks the identity `Θ = μ − m + E[V(1−A)]`. Replacing `A` by `G` in the last term costs `P = E[V(G−A)]`. Put `X = 1 − G − 0.0135 C`. Since `VC = 0`, the following bounds hold pointwise.

```text
V(1−G) ≤ max(X,0) ≤ X/2 + 5(X² + 0.35²)/7.
```

The quadratic inequality follows by squaring `X − 0.35` and `X + 0.35`. With `M = E[X²]`, summation gives

```text
Θ ≤ μ − m + P + (m − E[G] − 0.0135 t)/2 + 5(M + 0.35² m)/7.
```

All final bounds use `μ ≤ 0.999132`, `P ≤ 0.10659`, `E[G] ≥ 0.96752` and `t ≥ 3.187`.

## Numerical inputs and conclusions

* With `m ≥ 0.99999` and `M ≤ 0.122419574316`, `upper` proves `Θ ≤ 0.275409`.
* With `m ≥ 0.99999` and `M ≤ 0.122419574317`, `from_second` uses the same mass throughout to prove `Θ ≤ 0.275397`.
* With `m ≤ 1.00001`, `from_components` proves `Θ ≤ 0.275368` from the three component bounds

```text
E[G²] ≤ 0.24136/3.187 + 0.960252856562
E[CG] ≤ 0.295208 + 1.058761175118 t
E[C²] ≤ 14.475 t.
```

The last proof substitutes the exact expansion

```text
M = m − 2 E[G] + E[G²] + 2(0.0135)(E[CG] − t) + 0.0135² E[C²].
```

Combining terms first gives a positive coefficient on `m` and a negative coefficient on `t`. Only the upper mass and lower rate are needed in this argument. Separately, with `t ≤ 3.194`, the rounded component estimates give `M ≤ 0.122419574317` by `second_bound`. The last decimal allows for rounding of the mixed and two-label coefficients.

## Reproduction

From the research checkout with the pinned runtime, run `bash g41/bias/formal/check-proxy.sh`. [The verification log](proxy-checked.txt) records Lean 4.33.1, the source hash, theorem statements and axiom reports. The standalone module uses Mathlib and the offline non-root worker. All ten printed declarations depend only on the three standard axioms.

During development the arithmetic tactic could not clear a product containing a decimal in the denominator. The proof now uses the exact coefficient `5/7 = 1/(4 × 0.35)`. A misplaced documentation comment was also corrected.
