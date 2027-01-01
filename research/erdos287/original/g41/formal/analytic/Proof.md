# From the signed sums to the two estimates

Use \(k=11\cdot2^{4079}\), \(R=10000\cdot4083\,k^2\) and \(C=2^{2^R}\). The input to [the last step](G41Closed.lean) is a natural number \(M\) with \(C\le M\). The scope includes equality. Four objects matter throughout the proof.

* The **progression** fixes the shifts, linear forms, residue and wheel. A test uses a specific ordered pair of distinct labels in one of the eleven groups.
* A **term** retains a root assignment with its coefficient, the ordered sieve words, any marked primes and the congruences they determine. Its modulus includes the fixed factor \(F\).
* A **rectangle** is a sum over products \(mn\) in two specified intervals. Its coefficient is the centred function of the original product. Expanding it must reproduce the original signed sum.
* The **list** is a strictly increasing sequence of integers greater than one with exact reciprocal sum one. H2 allows weaker sets. The proof separates these two applications after constructing the witnesses.

## What has to be bounded

[PrimeTail and ProductTail](../small/G41Remainder.lean) are the two original hypotheses. The first uses the von Mangoldt function. The second counts ordered products of primes with membership in the specified bins. Both use the actual coefficients from the short polynomial, the original endpoints 2.997 and 2.999, and an absolute value **after** summation. Each is allowed half the stated error. Exchanging the labels for the reverse transfer calls the bound on the opposite ordered pair.

The [previous reduction](../tail/G41Boxes.lean) handles small complete moduli and exceptional divisor counts. With \(x\) the actual endpoint, \(v=\log x\) and \(q\) the complete modulus, the outstanding part is restricted to
\[
       \sqrt{x}\exp(-v^{0.1})<q\le x^{0.596585},\qquad
       \tau(q)<\exp(v^{0.03}).
\]
The lower edge is below the square root. The [centred main term](../tail/G41CenterKernel.lean) includes the fixed residue class and the totient correction. The [intermediate tests](../tail/G41Tight.lean) have a quarter of the allowance. The [centred tests](../tail/G41CenterTest.lean) have an eighth. [Boxes.required](../tail/G41Boxes.lean) gives the separate rectangular estimates that suffice after the costs of cutting the summations.

## Retain the original coefficients

The [decomposition](decomposition/G41HBBlendBranch.lean) uses one adaptive branch for a positive row. For a negative row it uses the three original choices with signs \(-,+,-\). The reverse branch has the empty mark list. In the Heath-Brown expansion and the [ordered count](decomposition/G41HBOrdered.lean) the variables with identical sizes still have separate positions. In particular the reverse count allows repeated primes wherever the original product does.

For a long elementary weight, 1 or a logarithm, one can sum first over that variable. This gives the smooth, or Type I, case. The [second case](decomposition/G41HBInput.lean) has two nontrivial coefficients. The fixed unit class is separated before the short character bounds are applied. The [estimates for short primes](decomposition/G41HBPrimeFixed.lean) retain the extra coprimality mask. The [truncation argument](decomposition/G41HBTrim.lean) pays for replacing the original coefficients on the actual support and for returning to them.

In the second case write \(\nu=\log N/v\) for the short scale. The [direct interval](summation/G41GroupWide.lean) is the full closed interval \([0.06499,0.33334]\). An intermediate convenience lemma on a smaller interval misses both edges. Subtracting 0.025002 puts the entire required interval in \([0.039988,0.308338]\), inside the original certificate \([0.03998,0.30834]\). The reverse interval is \([0.0588,0.221]\). The [actual instantiation](summation/G41GroupRequests.lean) uses different placement arguments for the two cases.

## What survives a change of variables

Fix the lengths and [encode a term](summation/G41GroupWords.lean) by its auxiliary factors, short word product, individual marks and remaining primes. The primes in the short word are distinct and ordered, so its product determines that word. A projected rectangle can contain combinations that did not occur together in the input. There are three checks.

1. The estimates that precede reconstruction use the actual arithmetic of the projected labels. [Arithmetic on crossed tuples](labels/G41SheetArithmetic.lean) and [the resulting identities](labels/G41SheetIdentities.lean) handle these conditions. Squarefreeness is still checked on the combination.
2. [Order and product membership](detection/G41CodeSeparation.lean) have finite expansions. [Reconstruction](labels/G41SheetReturn.lean) sums these expansions before requiring the original order and product bounds. [Membership of the recovered term](summation/G41GroupInsert.lean) puts a passing tuple back in the input group. The transformations preserve the value on the required congruence classes.
3. The split of the auxiliary product may depend on the whole assignment. [Placement](summation/G41GroupPlacement.lean) chooses it within the first grouping and transports it through the second. [The two partition costs](summation/G41GroupBins.lean) include every group. Empty groups contribute the empty sum.

The [arithmetic data](classical/G41ClassicalStage.lean), [smooth estimate](classical/G41ClassicalSpan.lean) and [bilinear estimate](labels/G41SheetExpansion.lean) use these checks on the same input. The uniform short-character bound and the [projected multiplicities](columns/G41SheetRanks.lean) are inputs to the [first square](columns/G41DoubleApplySlots.lean). [The signed frequency table](columns/G41DoublePanelSigned.lean) retains the dependence on the inside labels.

## The second square

In a nonnegative spectral sum the two vectors come from the same spectral level. [The indexing argument](trace/G41SignedIndex.lean) keeps an ordered factorization there. Equality of the two rotation denominators is unnecessary. The auxiliary product can be treated as a single coordinate in \([D^2,4D^2]\) with second coordinate 1. [The counting argument](trace/G41DivisorUnits.lean) recovers a unit class from both congruences involving the unit and its inverse, retaining the common-divisor multiplicity.

[The Fourier expansion](trace/G41FourierNetwork.lean) keeps both twists. [The determinant argument](trace/G41DivisorForm.lean) and [the zero case](trace/G41SignedGeometry.lean) account separately for the exceptional fibres. [Divisor ranks](trace/G41SignedClose.lean) split the sum so that the necessary factors are determined within each part. Costing this split permits the coefficient to depend on the complete original record. [The signed price](trace/G41SignedRates.lean) and [return to a rectangle](rectangles/G41PanelReturn.lean) include the frequency signs and all the partitions.

For the spectral input, [the classical estimate](../../../g39/signed/tools/Complete.lean) and [the two-height calculation](classical/G41ClassicalPhysical.lean) use the classical spectral support available in the pinned library. The separate averaged theorem in the G39 file has a Kim–Sarnak hypothesis. The proof here uses the classical branch. The physical lemma is parameterized by a real power at most 4. Its comment illustrates \(2+1/8\). [The application](trace/G41FourierPrice.lean) uses \(67/32=2+3/32\).

## Summation and return

[Group estimates](summation/G41GroupEstimates.lean) are summed at fixed lengths in [G41GroupLengths](summation/G41GroupLengths.lean). [Both cases](summation/G41GroupBoth.lean) quantify over the requested intervals. The [outer bound](decomposition/G41HBBlendReturn.lean) allows three full branch costs and discharges the rectangular tests. [Closed.tails](G41Closed.lean) recovers the original two inequalities. The [original arithmetic reduction](../small/G41Reduction.lean) then supplies the six moment estimates on the actual progression and two prime witnesses.

The prime-distribution input is separate from the classical spectral step. It uses [nonvanishing for real part greater than 7/8](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/GRH.lean), with an exception at the pole. The [dependency record](../../../README.md) describes the Dirichlet GRH development used to prove this theorem. The proof terms are included in the kernel replay. This choice differs from the paper argument in G39.

The common omitted pair starts at \(z\) with \(29970M<80001z\) and \(z+1\le M\). Each site has a prime divisor \(p\) with \(p^2>M\) and \(\lfloor M/p\rfloor!\,\lfloor M/p\rfloor<p\). Exact unit sums omit both sites. Even the full harmonic tail starting above the pair is too small to have mass one. [The ordered-list return](../../../g33/lean/G33Count.lean) therefore finds two successive terms differing by at least three. The [H2 return](../h2/G41H2Return.lean) uses full interval mass and the row tests on a candidate set. No equality of its mass with one is used.
