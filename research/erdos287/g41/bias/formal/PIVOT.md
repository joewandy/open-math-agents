# Which label contributes in a group with no prime hits?

[The pivot argument](../Pivot.md) reduces the remaining estimate to a signed sum over possible last survivors with two through eight prime factors. **The bound of 0.0405 for that sum is still open.** Lean checks the partition and its consequences subject to the stated hypotheses.

## Exact partition

[Pivot.lean](Pivot.lean) works with a finite set of labels and their integer values. Take the integer cutoff `mark` to be the floor of `X^(1/21)` in the proposed application. A label survives when all its prime divisors exceed the cutoff. The formal assumptions are

* Every value exceeds both one and the cutoff.
* Every value is less than the square of every value in the group.
* Distinct labels share no prime factor above the cutoff.

If any labels survive, exactly one survivor has the largest least prime factor. Lean proves that this is precisely the label for which **each other label has a strictly smaller prime divisor**. In a group containing a prime, this last survivor is itself prime. The size hypothesis gives this implication because the square of the least prime factor of a composite is at most the composite.

This separates the cases without imposing any restriction on how often primes occur together. The sum over composite last survivors has one term when the group contains a survivor and no prime, and zero terms otherwise. Factor counts include repetitions.

## The original weights and scores

[BiasPivot.lean](BiasPivot.lean) uses the original G41 point, group and label values. The score pays at least one third on primes and vanishes on values with a prime factor at or below the cutoff. A group with no survivors therefore has score zero. In each other group with no prime, the last survivor contributes the entire signed group deficit `1 − Y/t`, with `t = H/11`. Here `Y` is the full group score and `H` is the original weighted prime mass. Each term uses the original point weight divided by eleven.

The theorem `pivot_split` checks the exact three-way partition. The numerical input bounds for it are

| Contribution | Assumed upper bound |
|---|---:|
| Mass of groups without survivors | 0.001345 |
| Signed deficit for a last survivor with at least nine factors | 0.0010 |
| Signed deficit for a last survivor with two through eight factors | 0.0405 |

The first two bounds have separate paper arguments. All three remain hypotheses in Lean. With positive `H`, normalized score at most 0.999132 and sample mass at least 0.99999, `pivot_excess` gives an excess at most **0.041987**. No independence assumption, quartic average or deletion estimate enters this deduction.

Assume also that the sum of individual negative parts divided by `H` is at most 0.016108. Under `H/11 ≤ 3.194`, `pivot_paid` gives strict income above `0.086 H` and `Credit.Wins`. Under sample mass at most 1.00001, `pivot_forced` gives income above three times the sample mass and two occupied groups separated by three through eight positions at one point.

## Reproduction

From the research checkout run `bash g41/bias/formal/check-pivot.sh` with the pinned Lean runtime. [The offline run](pivot-checked.txt) verifies the source manifest, compiles the required sources against the pinned Mathlib binaries and prints the theorem statements and axiom reports.

The finite ranking proof passed its first check. The initial sample adapter had incompatible decision procedures for the same prime filter and an unspecified cutoff in the weighted rewrite. Explicitly identifying the filters and fixing the cutoff resolved these failures.
