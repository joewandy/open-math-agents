# Fractional credit for G41

**The weighted lower bound remains open.** Lean proves that 0.086 suffices on the actual G41 sample, conditional on the harmonic and single-prime inputs. This file supplies no distribution estimate for the credit.

## What would suffice

For a sample point `n`, each label `i` earns `q i n` only if `T i n` is prime. At each point the earnings in each of the 11 groups must be at most one. Empty groups automatically earn zero. Define `income` by summing all earnings against the existing weight `short b n`. The denominator `primeMass` counts **every** prime hit with its original weight, including repeated hits in the same group.

In [G41Credit.lean](G41Credit.lean), `Wins` asks for such payments with
`income ≥ 0.086 × primeMass`. The proof works in three steps.

1. If no two occupied groups are separated by 3 through 8 positions, the occupied groups fit in a circular arc of three positions. Their earnings total at most three. Thus `surplus` only needs `income > 3 × ∑ short`.
2. On the G41 sample, `Main.H` and `Main.Single` give `primeMass ≥ 0.99999 × 35` and `∑ short ≤ 1.00001`. Since `0.086 × 0.99999 × 35 = 3.0099699 > 3.00003`, `Wins` forces separation.
3. Given these inputs at `M ≥ Receipt.cut`, `Credit.gap` supplies the omitted adjacent pair and `G33.Safe M`. Given a `Ticket` for every grid point from `Receipt.cut` inclusive to `originalTop` exclusive, `Credit.h2` reduces Sloan’s H2 to `Receipt.Below Receipt.cut`.

## Exact maximum and the second moment

For each point and group write `C` for its number of prime hits. Use the weight `short b n` on every group at point `n`. Let `H = primeMass` be the weighted sum of `C`, `O = occupiedMass` the weighted count of groups with `C > 0`, and `J` the weighted sum of `C²`, including the diagonal.

In [Occupancy.lean](Occupancy.lean), `best` proves that **the maximum possible income is exactly O**. The payment `hitShare` gives each hit `1/C`, so every occupied group earns one. An empty group earns zero by the prime indicator, and Lean sets division by zero to zero. No allowed payment can improve on this. Hence `wins_iff` proves `Wins ↔ O ≥ 0.086 H` even when `H = 0`.

For an integer `m ≥ 1`, let `D_m` sum `(C − m)(C − m − 1)` over occupied groups with the same weights. The product is nonnegative because `C` is an integer. It vanishes at `m` and `m+1`. Theorems `D_nonneg` and `count_identity` prove nonnegativity and the exact identity

```text
m(m+1) O = (2m+1) H − J + D_m.
```

* At `m = 14`, the hypothesis `J ≤ 14.475 H` implies `O ≥ (83/1200) H ≥ 0.06916 H` by `from_J` and `from_J_decimal`. This guarantee falls short of 0.086.
* At `m = 11`, `wins_iff_eleven` proves `Wins ↔ J − D_11 ≤ 11.648 H`. The corrected second moment is an equivalent target. Its required arithmetic bound remains open.

## Candidate sets

`splitCap` allows any candidate pool containing all prime hits at each point. Split one unit equally among candidates in each group. Only prime hits earn their shares, so the earnings equal the prime count divided by the candidate count, with zero for an empty pool. The division is local to the point and group.

`fromMinorant` also accepts a signed lower bound for each share. It needs pointwise comparison only at prime hits. `byLabel` rewrites the total as one sum per marked label. These identities require no independence assumption. Controlling the resulting weighted sum, which may depend on every label, is a separate arithmetic problem.

For `sift`, every prime divisor must satisfy `log p > 0.34 × a.v`. On the actual sample, `covers` retains every prime hit and `noTriple` rules out divisibility by any product of three primes, including repeats. Candidates may still include products of two primes.

## Verification

From the research checkout with the pinned Lean runtime provisioned, run

```sh
bash g41/credit/formal/check.sh
```

[checked.txt](checked.txt) records a clean offline run. The verified non-root worker checked the original 93 source hashes and compiled the 30 modules needed here from source, including the circular geometry, bridge, credit and occupancy proofs. Lean 4.33.1 used the pinned Mathlib binaries. This check does not replay all of Mathlib.

[CreditAudit.lean](CreditAudit.lean) walks the dependencies of both conditional conclusions, the optimal payment theorem and both numerical corollaries. It checks for the expected one-prime and geometric results, rejects the earlier pair and transfer routes, and permits only `Classical.choice`, `Quot.sound` and `propext` as axioms. Some unused theorems in the imported geometry and bridge modules appear in the compilation log. The audit checks which declarations each conclusion actually uses.

The first development check failed because the imported modules did not provide `Finset.sum_div`. Rewriting division as multiplication by an inverse and applying `Finset.sum_mul` resolved the failed ratio proof. The cached rerun and the fresh source build both passed. The added occupancy results passed their first cached check and a new clean build.
