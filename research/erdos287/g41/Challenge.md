# Why the first attempts fell short

[Result](README.md) · [Current proof](Theorem.md) · [Correction record](Review.md)

## An attractive price can be unusable

In the signed sieve each marked configuration contributes with a sign. Dropping a positive term because it has no proved estimate can make a proposed upper bound artificially small. A first search using a single level failed to place positive cells on 54 marks. Its partial sum gave no certificate. A second design question was whether the same factor really had to be assigned the same way in both copies of the square.

[The final placement](assign/Packing.md) treats the two copies as separate variables. It records one level for each of 3,653,461 cells. The checker uses 767 maximal placements and verifies the reductions for the remaining cells. The [reversed bound](reverse/Packing.md) covers negative contributions. The numbers .5745 and 3.58 in the header of [the chosen table](assign/signed.json) describe the search. The proof uses the actual emitted levels and directed bounds.

## The finite agreement has limits

The [exponent calculation](spectral/exponents.txt) deliberately includes a failing control. The old exceptional term misses the target at the printed rational point. The new calculation retains both factors of the level and uses the inverse relation in a [product count](spectral/Count.md). The arithmetic in the exponent test alone cannot justify a spectral estimate.

The [phase controls](checks/phases.txt) also show why replacing an inverse by the original unit, or assuming an extra coprimality condition, would give a different count. The [Lean supplement](Additional.md) treats the original and enlarged summation domains separately. It leaves the bounds on the analytic transforms to the written argument.

## Why a better numerical fit alone misses the smaller case

The [last section of the decision](Decision.md#stopping-decision-at-the-other-scale) compares an idealized upper bound below 1.89 with a required value above 2.526 at $a=434$. Even setting the entire pair cost to zero leaves a deficit in that particular comparison. The calculation leaves other approaches, including list-dependent omissions, open.
