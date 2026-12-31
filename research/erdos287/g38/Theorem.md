# A prescribed maximum with many forced omissions

> G38 states a conditional reduction. [G39](../g39/Theorem.md) supplies the subsequent paper argument on its named inputs.

**Result for review, conditional on the prime estimates in [Analysis](Analysis.md).** All logarithms are natural. The analytic input includes an extension of a distribution estimate to the actual main and auxiliary divisors. The numerical and formal checks do not prove this input.

For integers $j\ge2402$ take

```math
k=2^j,\quad J=j+1,\quad R=k^k,\quad
 M_0(j)=2^{\,2^{10000Jk^2}},\qquad L=\log M .
```

Fix any integer $M\ge M_0(j)$ before choosing prime hits. There are positive coprime integers $a,b$ and a set $Y_*$ of integers with

```math
\#Y_*>\frac{M}{L^{250k}}>M^{.999},\qquad
 \frac{1-5/R}{3} M< z<z+1\le M\quad(z\in Y_*).
```

The pairs $(z,z+1)$ are disjoint. For every $z$ we have

```math
z=a p_z,\qquad z+1=b q_z
```

with all the primes across **all** these sites different and greater than $M^{.99}$. Each cofactor is at most $L^{1/8}$. Every subset of $[2,M]$ with reciprocal sum one omits all of these sites.

More generally if an arbitrary subset uses $t$ of the sites, counting both if it uses both members of a pair, the reduced denominator of its sum is divisible by at least $t$ different primes above $M^{.99}$. No closeness to one is needed. The primes and the sites are common to all subsets. The multipliers are fixed within each cap. Nothing asserts the same multipliers work at every cap.

## A maximum fixed in advance

Put $P=3181$, a prime. At **every**

```math
M=10P^r\ge M_0(2402),\qquad r\ge1,
```

an exact list exists and every exact list ending there has a successive gap of at least three. More than $M^{.999}$ disjoint missed pairs are inside the span of each list. In particular this applies at the assigned integer

```math
10\cdot3181^{\,2^{\,2^{8200}}}.
```

Its third logarithm is between 5683.44036741 and 5683.44036886, compared with 3346.50735583 to 3346.50735728 for the sufficient cutoff and over 7875 for [G35](../g35/Theorem.md). The scale checks and assigned case use rational intervals. The distance from the first denominator to the last of a list can include many of the missed pairs in just one jump. The count is not a lower bound on the number of jumps.

**Unconditional endpoint proof.** With $C=2520$ the packets

```math
\{2,3,7,45,840\},\quad \{1,4,84\},\quad \{3,4,5,7,8,9,10\}
```

have reciprocal sums $(C-1)/C,(P-1)/C,P/C$ respectively. Take the first, each middle packet scaled by $P^i$ for $1\le i<r$, then the last scaled by $P^r$. This is a strictly increasing list with the desired last term. The middle packets contribute $(1-P^{1-r})/C$ and the last contributes $P^{1-r}/C$.

Conversely, let $A$ be **any** set through $10P^r$ containing the maximum. Suppose the denominator of its reciprocal sum is not divisible by $P^r$, as holds for an exact list. Multiply its sum by $P^r$, then reduce at $P$. Terms with smaller valuation disappear and the row
$D_A=\{i:iP^r\in A\}$ must satisfy $P\mid\sum_{i\in D_A} C/i$. The maximum ensures a positive sum. The entire row 4 through 10 would contribute only 2761, so some cofactor at most 3 occurs.

In fact the row must be the displayed last packet. The total through 10 is 7381, leaving only 3181 and 6362 as possible positive multiples. Modulo three the only nonzero term comes from 9 and has residue one. This forces 3181 and inclusion of 9. Parity forces 8, and reduction modulo five with 10 already selected forces 5. Modulo seven forces 7. The remaining 1470 must be made from $2520,1260,840,630,420$, whose only solution is $840+630$. The [kernel proof](lean/G38Top.lean) checks the complete row for exact lists. [G28, (2)](../g28/Optimal.md) separately gives an exact list starting at $3P^r$ at the assigned scale. This last existence assertion uses the G28 completion argument. Neither attainment nor the forced early entry requires it.

## Consequences for the same list

* If the final term is $M$ and the first is at most $(1-5/R)M/3$, all the pairs are inside the span. For an exact list the selected maximum cannot itself be in a pair. Taking the last selected term below any pair and the next selected term proves the successive gap. In particular $.332M$ is always a sufficient start bound. The prescribed family has first term at most $.3M$.
* If $M=Kp^e,\ p>K$ prime and the largest possible minimum cofactor of a legal top row containing $K$ is $f$, then $f/K<1/3$ and $K\le R/10$ suffice. Indeed $K-3f\ge1$ gives $3f/K\le1-1/K<1-5/R$. A missing legal row means unattainability. For each fixed $K$, taking $j$ sufficiently large covers every such strict inequality once $M\ge M_0(j)$. No inference at equality follows from this step.
* At $M=10P^r$ even a set with a different sum, containing $M$ and lacking any gap of three, must have a reduced denominator divisible by $P^r$ **or** by more than $M^{.999}$ distinct primes above $M^{.99}$. In the second alternative every pair is in the span and the set must touch every one. This uses the endpoint and the denominator test on exactly the same set.

The proof proceeds through [the analytic estimates](Analysis.md), [the count and its transfer to sites](Count.md), and the selection and denominator check. This result does not decide the two G37 assignments, for which exact starts above .36 are possible. The number of cases beyond the earlier sufficient guarantees is not a measure of how much of the remaining universal problem has been solved.
