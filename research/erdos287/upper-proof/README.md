# The large-denominator theorem

[Overview](../README.md) · [Proof source](../lean/PriorUpper.lean) · [Verification](../reproduction/README.md)

Set $k=145\cdot 2^{400000000000}$ and $T=2^{2^{4096k^{10}}}$. For each $M\ge T$, the proof fixes a consecutive pair of integers before any list is given. Every set of distinct denominators in $[2,M]$ with reciprocal sum one must omit both. The total reciprocal mass available above the first position is too small to reach one.

The threshold is the one in [Xuyang Peng's Theorem 1.2](https://hexagonmath.org/pdf/2612.00039v1#page=1). Our proof retains the 145-group construction, permits a small cofactor in a linear form and derives the prime hits from counts for individual primes and pairs of divisor tests on integers.

## How the prime hits are used

Write $a_i$ for the ordered labels and $D$ for their least common multiple. The construction arranges that $a_j-a_i$ divides $a_i$ when $i<j$. Therefore the two numbers

$$
z=\frac{Dn+a_i}{a_j-a_i},\qquad z+1=\frac{Dn+a_j}{a_j-a_i}
$$

are consecutive integers. The spacing bounds put them in the required part of the denominator interval. Two large prime divisors at the same input $n$ force the omissions.

## Reading the proof

The [upper reduction](../lean/OMAReductions/R_Erdos287_erdos_287_R1_H2_R3_H3_R1.lean) names four hypotheses. The first three supply the template, separation argument and weighted sample. Its fourth hypothesis concerns the middle interval and remains open.

The combined source [PriorUpper.lean](../lean/PriorUpper.lean) contains the full sampling proof, including the content planned for the follow-up to [PR #377688](https://github.com/lefttosolve2/open-math-agents/pull/377688). The last declarations are in `Gap287.G21`.

| Declaration | Meaning |
|---|---|
| [`sampling`](../lean/PriorUpper.lean#L27326) | Supplies the third hypothesis of the local upper reduction. |
| [`arithmetic_pair`](../lean/PriorUpper.lean#L27330) | Produces neighbouring integers with the required prime divisors. |
| [`fixed_upper`](../lean/PriorUpper.lean#L27341) | Gives the two explicit divisibility obstructions. |
| [`forbidden_neighbors`](../lean/PriorUpper.lean#L27378) | Every actual list misses both integers. |
| [`independent_upper`](../lean/PriorUpper.lean#L27395) | The obstruction also holds for independent prime choices. |
| [`upper`](../lean/PriorUpper.lean#L27409) | Establishes the original gap assertion for $M\ge T$. |
| [`sloan_of_middle`](../lean/PriorUpper.lean#L27420) | Combines this proof with the remaining independent-choice hypothesis if supplied. |

This source is large. If GitHub limits the preview, [download the raw Lean file](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-g41-original/research/erdos287/lean/PriorUpper.lean) and search for `namespace Gap287.G21`. Use the complete package for compilation.
