# What the precision theorem says about Erdős 287

Continue with [the hypotheses and notation](Precision.md). In each statement the same list has to realize the edge, arithmetic and mass conditions. An exact sum means equality of rational numbers. An approximation from a specified side has a **strictly nonzero** error.

## A precise test with actual prime congruences

At a prime $p>W$, $p^2>N$. The selected mass is integral at $p$ if and only if the prescribed bits on that row satisfy

```math
\sum_{pj\in I,\ \pi(pj)=1}j^{-1}=0\bmod p .
```

Indeed multiply by $p$ and use the fact that the other sites have denominator prime to $p$. Impose these tests at **every** $p>W$, in addition to (1), and fix $u=1$. This retains the true conditions of a unit sum at all the specified primes. If one of them is in $S$ as well, the tests agree. Let $\mathcal A$ be any nonempty family of prescriptions passing these checks and the endpoint rules. They may include compulsory missed pairs. Choose $B,D$ as in the theorem.

**Sharp error separately for each sign.** Among lists with any of these prescriptions, the stated local tests and no additional misses, both closest strictly different values satisfy

```math
\boxed{\log d_\pm(1)=-W+J+o(W).}                    \tag{10}
```

For the upper bound apply the construction to any one prescription. For the lower bound, $C_* R$ itself is integral since every prime larger than $W$ cancels. At $S\cup B$ the mass is integral and congruent to one to the required precision. Thus $C_*(R-1)$, if nonzero, is an integer divisible by $D\prod_{p\in B}p$. This lower bound holds even with arbitrary missed pairs. Taking the minimum over prescriptions cannot improve the exponent. In the other direction, a strict error below the resulting integer spacing is impossible. Equality at one remains possible in principle.

**Optimal missed pairs in the approximation problem.** Fix $0<\epsilon<\delta$. Require a strict mass error on either specified side of one below

```math
\exp(-W+J+\epsilon W).                   \tag{11}
```

Minimize the number of missed pairs among lists with both endpoints present, satisfying these actual local tests. This minimum equals the minimum of $|U_\pi|$ among permitted prescriptions, with value infinity for an empty family. Indeed any extension misses those pairs. For any minimizing prescription the theorem attains exactly those misses and the required side and tolerance. The same proof works for each monotone cost of the set of misses and for any requirements to cover a specified set of edges. No error in the number of missed pairs is needed. It is the **mass** which has a tolerance.

In particular, for a no-gap test one must genuinely solve the simultaneous row problem on the prescribed sites. If those sites can be covered legally then adding the screened prime tests and (11) cannot refute them. If no pattern can cover them, integrality and the endpoints have already failed before the extra tests. This is an eventual implication with no quantitative onset in the remaining interval. It does not assume that any such gap-free legal pattern actually exists at large scales.

## A family where the arithmetic tests and the optimization are nonempty

Take $N=30^j,\ m=N/5$, with $j$ large. Every prime power dividing either end is at most $5^j<\sqrt N$. Thus neither end is pinned. Even taking $S$ to be every prime through $N^{.01}$, all prescribed sites can be omitted. These choices are legal for (1) and every very short ordinary row. There can be many missed pairs, all charged to specified sites in this example. The minimum in the preceding section is finite.

For an instance with many further tests, take $a=1/10,\ b=1/4$, $B=B_*$ and $D=\prod_{p\in B}p^2$. The prime number theorem gives

```math
\sum_{p\in B}\log p=(.15+o(1))W,\qquad J=(.45+o(1))W .
```

Thus with integrality at all the tested primes and **two additional digits at every member of the band**, the best strict errors have log $-(.55+o(1))W$ on each side, including when we use only prescriptions minimizing the number of missed pairs. Even adding a modulus supported on the small bases with log $o(W)$ changes neither leading constant. With a positive budget one can instead spend $\lambda W+o(W)$ on further digits and obtain $-(.55-\lambda+o(1))W$ for fixed $0<\lambda<.55$.

The endpoints here also occur in genuine exact sums for large $j$, using the separate [G28 endpoint result](../g28/Optimal.md#1-an-endpoint-test-with-an-attainable-bound) on paper. Its two tests impose no extra mask since both endpoints divide its square-root multiplier and $m\le.36N$. For **every** exact list on these endpoints, we may prescribe its own bits, then produce both strict approximations with no missed pair outside the original misses. The changed lists can cover more pairs. There is no assertion that an optimum for (11) is the optimum for exact sums.

## How many different masses?

For the same fixed prescription as in (3), consider any closed subinterval of $[.99,1.01]$ of length $s$ with $W-J+\log s\ge c W$ for a fixed $c>0$. The number of **different attained masses** in it has logarithm

```math
W-J+\log s+o(W).
```

Spacing (4) bounds it above. Subdivide into separated intervals of width $3\exp(-W+J+\epsilon W)$ with $0<\epsilon<c$. Apply (3) to each midpoint and let $\epsilon$ decrease. This argument uses uniformity in the target. Counting masks with identical mass would invalidate the upper bound.

## Where the return stops

For $S=B=\varnothing,\ D=1$, prescribe **ones** on all very short rows. There are no forced misses. By (3) the resulting endpoint-preserving covers straddle one at optimal two-sided log error $-W+o(W)$. Yet any prime in $(N/2,N]$ has just one multiple in the interval, is prescribed present, and prevents equality. Such a prime exists for every sufficiently large $N$ by prime counting. This example concerns the version **without** integrality at the very short rows. It is excluded by the strengthened hypotheses of (10).

Once integrality at all the very short rows is required, forcing the exact mass still requires the *particular* target. A near-complete residue image may omit precisely the needed class. The numerator sieve in [Precision](Precision.md) uses a long progression. A single integer is outside its guarantee. There is a further distinction between a band with a negligible exceptional fraction and **every** prime in that band. An adversary may use even one exceptional prime. Neither issue can be removed by rounding a nearly exact sum to one.
