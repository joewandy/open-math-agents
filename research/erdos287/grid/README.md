# One covering set characterises the independent prime test

[Overview](../README.md) · [Check the statements](../lean/GridInspect.lean)

We prove an equivalence in Lean for [the first G21 reduction](../lean/OMAReductions/R_Erdos287_erdos_287_R1_H2_R3_H3_R1.lean#L102-L112). This identifies exactly what a proof or disproof of the middle hypothesis H4 must establish. We do not assume H4 or deduce that it holds.

## The condition

Fix $2\le A\le B$. Write
$$
 C=\operatorname{lcm}(2,\ldots,B),\qquad R=\prod_{p\le B,\ p\ {\rm prime}}p,\qquad Q=C/R.
$$
Say $S\subseteq[A,B]$ covers the interval if it contains at least one of $j,j+1$ for each $A\le j<B$. It need not contain either prescribed endpoint. The following three conditions are equivalent.

1. There is a choice of primes and common denominator that forces a missed pair for every family of independent legal choices, as specified by H4 at this interval.
2. Every covering set $S$ satisfies $Q\sum_{n\in S}1/n\notin\mathbb Z$.
3. For every covering set $S$ there is a prime $p\le B$ for which
   $$
   \sum_{j:\,jP\in S} j^{-1}\ne0\pmod p,\qquad P=p^{\lfloor\log_p B\rfloor}.
   $$

[Core](../lean/Core.lean) proves the equivalence between 1 and nonexistence of a cover with all prime divisibilities. Its theorem **middle_iff** uses the actual H4 imported from G21 with the original cutoffs, interval quantifiers and harmonic condition. [Grid](../lean/Grid.lean) proves the equivalences to 2 and 3 in **grid_iff** and **inverse_iff**. The Lean version of the integral test uses a natural number since the sum is nonnegative.

## Why a single set works

For $2\le n\le B$ the contribution $C/n$ survives modulo $p$ exactly when $P\mid n$. Indeed $P\mid C$ and $pP\nmid C$. Otherwise every $n\le B$ would divide $C/p$, contradicting minimality. Also $pP>B$ and $p\le P$, so $P>\sqrt B$. Two such powers with different prime bases are coprime and their product exceeds $B$. No site has two surviving contributions.

Use all primes through $B$ and the denominator $C$. If the independent choices avoid a missed pair, include every site except those rejected by the prime at which its contribution survives. Every adjacent pair remains covered, and the sum of the $C/n$ over these sites vanishes modulo each prime. Conversely, suppose a covering set satisfies all these divisibilities. For **any** allowed $D$, the quotient $D/C$ is a natural number. Scaling all contributions preserves the divisibilities. Use the multiples of each prime within the covering set as its independent choice. Dropping the nonmultiples costs zero modulo that prime, and a prime above $B$ has no multiples here. This avoids a missed pair for every proposed certificate.

Distinct primes are coprime, so the divisibilities together say $R\mid\sum_{n\in S} C/n$, precisely condition 2 with the negation removed for this $S$. On the surviving terms for $p$ we can instead cancel $C/P$ modulo $p$. The cofactor $j$ is less than $p$, yielding condition 3.

## Interpretation

At $B=12$, $C=27720$, $R=2310$ and $Q=12$. For prime 2 only site 8 contributes, for 3 only site 9 contributes. Both are therefore forbidden. Although 6 is divisible by both 2 and 3, it contributes to neither condition. Coverage of any interval containing both 8 and 9 is impossible. The example is outside the middle and only illustrates the equivalence.

A sum of one would be integral after multiplication by $Q$. The converse allows much more freedom. This is why one must solve the grid problem on its own terms when pursuing H4. It is also why the local subset sums use only the largest permitted power of each prime, even at intervals where no multiple of that power is selected.
