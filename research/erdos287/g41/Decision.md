# G41 decision

**The larger prescribed maximum is excluded on the named analytic inputs.** The new result covers a whole interval of maxima and decides the sign that G40 left open at $a=8200$. The smaller case $a=434$ and Erdős 287 as a whole remain open here. The universal bound leaves a finite interval of unresolved cases.

Write $N_a=42\cdot30^{2^{2^a}}$. An exact list has strictly increasing integer denominators greater than one and reciprocal sum one. The last denominator is its maximum. A missing adjacent pair inside the span forces a successive difference of at least three.

## What is decided

| Test | Outcome |
|---|---|
| One maximum chosen before the argument | Every exact list ending at $N_{8200}$ has a gap of at least three. This includes lists starting at $.36N_{8200}$. The [G40 existence of these late starts](../g40/Assigned.md) remains a separate paper result. |
| The G40 start comparison | [Equation (17)](compare/README.md) gives $T>U+.0065N_{8200}$. Even the earliest start compatible with covering all retained pairs is later than any start allowing mass one. No assumption of a common optimizer enters the argument. |
| All maxima | For $k=11\cdot2^{4079},\ R=10000\cdot4083\cdot k^2$, every integer $M\ge2^{2^R}$ is excluded. The third natural logarithm at the cutoff is about 5676.65, down from about 7875.64 in [G35](../g35/Theorem.md) and [G39](../g39/marks/Return.md). These are logarithms of maxima, not numbers of digits. |
| The assigned family | [Exactly 3,172 more integer indices](family/README.md), $8191\le a\le11362$, meet this all-start cutoff than met the previous one. The comparison counts indices of this family only. Every $42\cdot30^r$, for integer $r\ge0$, occurs in a list by elementary induction. |
| Size of the obstruction | At each covered maximum [more than $M^{.999}$ disjoint pairs](many/Proof.md) are absent in every exact list. All have the same two multipliers at that maximum. A single jump may contain many such pairs. This lower bound gives neither a positive fraction of all pairs nor an asymptotic minimum. |
| Smaller maximum | The new estimate does not reach $N_{434}$. The earlier partial exclusion through a start at $.1395N_{434}$ in [G40](../g40/Starts.md) remains. No claim is made for the remaining starts. |

## Why the new proof passes

The [previous estimate](../g39/Assigned.md) at the larger assignment put a pair above $.332N$. Both omissions could lie before an actual first term. We needed correlated hits far enough apart on the **same input**. The present position is above $2.997N/8.0001>N/e$. Even the sum of the entire tail above the pair falls short of one. The stronger statement uses the same reasoning for lists of mass at least .99, charging a separate large prime divisor of the reduced denominator for each touched site.

The [first trial](Challenge.md) could not accommodate all the positive weights. Merely increasing the radius leaves terms in the square outside the proved range. The revised proof keeps the two factors making up the actual spectral level. In a nonnegative spectral sum both copies can then use one fixed factorization. The inverse relation in the next trace formula constrains two small products at once. Their residuals determine both factors up to divisor choices when neither vanishes. The cases with one or both residuals zero are charged explicitly.

This extra estimate only helps if one can apply it to the whole weighted comparison. The [second change](assign/Moving.md) splits the smooth auxiliary divisor, keeping individual residues. The two copies of an unshared main factor may be assigned differently. The cost is a determinant divided by a varying divisor at a reduced level. [Spacing of fractions and the new product count](assign/Reduced.md) pay that cost, including the common divisors. The [placement check](assign/Packing.md) connects these estimates to all 3,653,461 cells. The [reversal](reverse/Packing.md) covers the correction for every negative profile.

With the longer support there are over 35 hits in the normalized first estimate. The upper rate for a pair within a group is below 3.398. The [square comparison](Theorem.md#location-and-the-actual-list) therefore has strict surplus greater than .001 times the squared rate of hits. It forces two appropriate groups at one sample point. The [return to G40](compare/README.md) keeps the primes supporting the two positions. Knowing just that all exact sums miss some pair would not prove the bound on the relaxed row optimum.

## Strength of evidence

Read the [corrections and independent checks](Review.md) with the [corrected theorem](Theorem.md). The new analytic deduction is a paper proof using the stated character and sieve estimates and specific spectral inputs, including those in Peng v1 and Pascadi v2. A second integration used the same chosen weights and level data. It independently checked the numerical integrals. It did not derive the distribution theorem. The independent AI readings cover the specified mathematical implications, with a common operator. The Lean checks cover particular deductions, including the original comparison on its hypotheses and the exact family cutoff calculation. Neither a fully formal proof nor independent human review of this new argument has been obtained. We make no priority claim. The continuous lower exclusion is unchanged.

## Stopping decision at the other scale

See [the earlier attempts](Challenge.md). The numerator method still lacks an incidence bound at the necessary location. No new obstruction at 434 came from the multi-weight trial. The spectral redesign did deliver the missing estimate at 8200.

At 434 even the ideal bound for this particular eleven-group method fails. Keep its onset formula, support radius .0125 and long fraction .474. The [same simplex comparison](../g39/Assigned.md#rebuild-the-comparison-at-the-assigned-scale) with the changed radius gives, for an admissible dimension $k\ge2$,

```math
10000Jk^2<2^{434}+3,\qquad k<2^{217},\qquad
  T_{\rm hits}\le .0125\frac{k\log k}{k-1}<1.89 .
```

The last function increases since $k-1>\log k$. Use $\log2<.694$ at the upper endpoint. Even setting the pair price and all errors to zero still requires $T_{\rm hits}>3-.474=2.526$. This rules out continuing by price improvement alone **within this comparison**. There is no corresponding bound on other possible proofs or on the true number of prime pairs.

A further attack on 434 would need a genuinely different source of pairs, a changed comparison with an attainable required first rate, a joint row contradiction using less than a compulsory pair, or a covering selection with a verified return to exact unit mass. Additional decimal places in the price or a reformulation of $T$ and $U$ cannot meet that test. A check of the new analytic argument against its original sources would be separate from a new attack.
