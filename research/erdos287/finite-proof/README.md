# The continuous finite proof

[Overview](../README.md) · [Source index](../reproduction/sources.tsv) · [Verification](../reproduction/README.md)

Let $M$ be the largest denominator of an exact sum. We prove the required gap for **every** $M$ through the endpoint $U$. In particular, we check the joins between intervals, where an off-by-one error could otherwise leave a single maximum uncovered.

## How one pair rules out a whole interval

Suppose that $z$ and $z+1$ are both forbidden and that the sum of all reciprocals strictly above $z$ through $M$ is less than one. Our list must start at or below $z$. It must then cross both missing positions on the way to $M$. The jump has size at least three. If $M$ itself is forbidden there is no such list.

For a small example take $M=50$. Among the denominators from 2 to 50 the multiples of 19 are 19 and 38. Multiply the unit-sum equation by a common denominator and reduce modulo 19. After removing an invertible common factor, the only possible contributions are 2 and 1. No nonempty subset sums to 0 modulo 19. Hence 38 is forbidden. For 13 the multiples are 13, 26 and 39. The contributions are 6, 3 and 2, totalling only 11, so 39 is forbidden too. The terms above 38 have total at most $12/39<1$. This gives the required crossing.

At large scales we certify primality, a common multiple for the small factors, the two consecutive positions and the endpoints where the inequalities hold. One such certificate covers many values of $M$ at once.

## How the current proof reaches 5,118 digits

The first 12,949 rows below are shared between the two finite calculations. The later calculation follows [Sloan's day 27 certificate](https://github.com/sloan111/open-math-agents/blob/cc705481dd87ac689b74a6c1aa26f9a39122944b/research/erdos287/day27/certificate.txt) for another 3,495 rows, giving 16,444 in total. The certificate's SHA-256 is `477f31ea9437ad1986b675573afc239199874e72603dd14a594195a5347af099`. The numerical witnesses are embedded in Lean.

1. [Day27Rows](../lean/Day27Rows.lean) and [Day27End](../lean/Day27End.lean) lead to the [checked endpoint](../lean/Day27Inspect.lean) $X=\lfloor1053741\cdot 2^{16970}/10^6\rfloor$.
2. [First](../lean/First.lean) reuses the terminal pair with a larger cofactor cap of 14,050. This reaches $Y_0=5\cdot 2^{16968}$.
3. [Series](../lean/Series.lean) applies one [general lemma](../lean/Band.lean) 23 times. Each interval ends at $5/2$ times its lower endpoint. The new [complement argument](../new-ranges/README.md) handles rows where comparing the total weight with the prime fails.
4. [Resolution](../lean/Resolution.lean) joins these intervals through $U=5^{24}2^{16945}$. The [arithmetic cross-check](../evidence/g24/audit.txt) gives $1685762288<U/X<1685762289$. The extension is finite. Supplying suitable prime pairs indefinitely remains open.

## Earlier finite calculation from 27 December

This route shares the prefix and takes a different last step. The symbols $X_0$ and $U_0$ below denote its historical cutoffs.


Write $X_0=\lfloor1116544\cdot 2^{13475}/1000000\rfloor$.

| Inclusive range | Evidence |
|---|---|
| Through 37 | [FiniteRoot](../lean/FiniteRoot.lean) uses [FiniteBase](../lean/FiniteBase.lean), adapted from Zed-Rez. |
| 38 through $2^{2202}-1$ | [Prefix](../lean/Prefix.lean) combines four initial windows and 1,676 rows from Sloan. |
| $2^{2202}$ through $2^{13475}-1$ | [AllBands](../lean/AllBands.lean#L187) joins 177 groups covering the next 11,273 rows. |
| $2^{13475}$ through $X_0$ | [FiniteEnd](../lean/FiniteEnd.lean) uses a new adjacent pair with multipliers 2,565 and 2,566. |
| $X_0+1$ through $U_0$ | [LocalBand](../lean/LocalBand.lean#L390-L398) joins 30 intervals using [24 pairs](../lean/Lift.lean) and [six fresh pairs](../lean/Fresh.lean). |

The input for the first 12,949 rows is [Sloan's nine-hour certificate](https://github.com/sloan111/open-math-agents/blob/840f9ed3b14f0e3a24888ba1f75d9031333ef1a6/research/erdos287/nine-hours/certificate.txt), SHA-256 `7ba05eee27c8c35fa49989aace2c5a298228b66db9fc4d473a6b342394a4d5e2`. All numerical inputs needed by Lean are embedded. For an example see [the first generated group](../lean/Dyad2202.lean), [the row test](../lean/FiniteEntry.lean) and [the arithmetic criterion](../lean/FinitePower.lean). The kernel checks both prime witnesses in each of the 11,273 later rows.

## Scope of the earlier calculation

[Conclusion](../lean/Conclusion.lean) proves Sloan's original finite hypothesis and then extends the coverage. The historical intermediate reduction in this package uses a **separate last interval**. Sloan's [later two-part split](https://lefttosolve.com/r/152955) asks for a full final dyadic interval. These statements differ even though they use similar file names. The package should be built in isolation.

Our bound $U_0$ is about $1.2754\cdot 10^{4066}$. The factor relative to $X_0$ exceeds $2^{32}$. This finite calculation supplies no guarantee at the next doubling.
