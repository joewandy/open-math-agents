# A deletion test on the weighted groups

[BiasDeletion.lean](BiasDeletion.lean) proves a sufficient condition for the score bound. It does not establish the required arithmetic bound on the deletion sum.

For any finite collection of point and group pairs with nonnegative weights, let `E` denote weighted summation. Take `C` to be the natural prime count in each group. Write `m = E[1]`, `t = E[C]`, and let `Z` be the composite score divided by `t`. Define

```text
U(c) = 1[c > 0]
h(c) = 0.0394/(c+1.4) + 0.1495/(c+1.4)² + 0.5387/(c+1.4)³
k(c) = c h(c−1) − t h(c)
r(c) = U(c) − k(c)
D    = E[k(C)(Z−1)]
Θ    = E[U(C)(C/(3t) + Z − 1)].
```

The first term of `k(0)` vanishes. For `3.187 ≤ t ≤ 3.194`, Lean proves `0.9584 ≤ r(c) ≤ 0.9606` for every natural `c`. It checks counts zero through three separately. For the rest, clearing the positive denominators gives two polynomials with nonnegative coefficients in `c−4`.

The exact identity is `Θ − D = 1/3 + E[r(C)(Z−1)]`. With `E[max(−Z,0)] ≤ 0.016108`, the following implications hold independently.

| Additional bounds | Conclusion |
|---|---|
| `m ≥ 0.99999` and `E[Z] ≤ 0.999132 − 1/3` | `Θ ≤ 0.01455 + D` |
| `m ≤ 1.00001` and `E[Z] ≥ 0.999131 − 1/3` | `0.01078 + D ≤ Θ` |

Thus the first row and `D ≤ 0.02745` imply `Θ ≤ 0.042`. This result keeps the original mass and assumes no independence.

From the research checkout, run `bash g41/bias/formal/check-deletion.sh` using the pinned runtime. [The offline verification](deletion-checked.txt) used Lean 4.33.1 with warnings as errors. The six printed declarations use only the three standard axioms. An initial check reported an extra tactic after clearing the denominators in `h_eq`. Removing the redundant step resolved the error.
