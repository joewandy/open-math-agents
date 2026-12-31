# Which parts of the divisor information can we actually use?

## The attempted saving in the modulus

In the [G35 sample](../g35/Theorem.md) each short row has a product of divisors at most $X^{.0095}$. The product of two rows has modulus at most $X^{.019}$. The reference norm nearly always comes from equal rows. There the two sets of divisors need to be counted only once. Could we double the length of a row and still use the same distribution bounds?

No termwise transfer does this. One row may contain a product of distinct small primes with total log length just under its allowed maximum. Another may contain a disjoint product of equal size in logarithmic scale. For instance for a new limit .014 one may take $13\cdot10^{10}$ primes per row of log lengths in $(.99,1)\cdot10^{-13}$, each row on distinct ordinary labels. Each product has length between .01287 and .013. The two-root removals do not affect those labels. The coefficients in the polynomial are positive. Taking the indicator at every chosen prime in the expansion of the two rows gives a nonzero coefficient and a modulus above $X^{.02574}$. The distinct root assignments are compatible by the Chinese remainder theorem. In the ordinary reference average an isolated centered factor has mean zero, but estimating the actual prime sum with that factor is exactly the distribution problem. The main term alone cannot authorize an estimate with smaller support. This tests individual products, without claiming they cannot cancel collectively.

A second trial used the [second square of the dispersion argument](../g22/adversarial/shared-distribution.md). At fixed short pair the auxiliary modulus $q$ divides a nonzero difference, yet the smooth rectangular majorant after Cauchy forgets that restriction. The coefficient of $h/a$ in the correction needs $b_1 c s_0\bmod q$, with $c=n_1r_2,\ z=n_2 b_1$. At units, the relation

```math
c b_1-z r_2=q t s_0 b_1 r_2
```

does recover this coefficient given $b_1/r_2\bmod q^2$ when $t$ is also a unit. But only its residue $z/c\bmod q$ is supplied by the rectangle. Keeping the residue modulo $q^2$ gives $q$ lifts over a given $c,z,q$, the same number of choices as the old frozen residue. On the zero determinant no additional congruence cuts down the moduli. This version does not remove a power of $Q$. We do not infer that every dispersion estimate pays this cost.

## Test two full factor profiles

In a finite comparison let a profile $x$ be the cycle lengths in a uniform permutation of $n$ symbols. A mark $s$ selects specified numbers of cycles of each length. Write $C_s(x)$ for the product of binomial coefficients counting the choices. If $m_i$ gives multiplicities in $s$, then

```math
\mathbb E C_s=\prod_i (i^{m_i} m_i!)^{-1}\quad(\text{total length at most }n)
```

by removing the selected cycles. Call the one-cycle profile $p$. The dual test asks how heavily one may weight $p$ while retaining every marked expectation of length through $m$, with a density $0\le w\le h$. This is a finite screening problem as in the signed-test alternative. In a second version we condition on all cycles being at least a minimum size and use the conditioned expectations throughout.

Keeping a full profile with all the opposite marks is a real restriction on a law of two profiles. But when $w(p)=r>1$ and $w\le r$ throughout, a single feasible law supplies a simultaneous test in both directions. Against two independent reference profiles take density

```math
1+\frac{(w(x)-1)(w(y)-1)}{r-1}.
```

It is nonnegative, gives both full marginals and all the mixed one-sided conditional mark expectations, and has value $r$ at $(p,p)$. This implication uses the cap $r$ itself. The numerical tests with $w\le h$ and $h>r$ do not certify this construction. In particular a test of total size at most $2m$ has at least one side of size at most $m$. Such tests are already implied by the one-sided constraints in the construction. A smaller cap, extra arithmetic coupling of two large sides or a different mark law could change these conclusions.

The discrete screen has attractive small prices. With lengths through half the total, cap four and no conditioning the fitted maximum rises from 3.045854 at 18 to 3.342533 at 34. A restriction to parts at least four and total 64 gives 2.452971 at level 35 with cap 3.6. See all runs, including the three dual simplex timeouts and their completed interior point replacements. These finite differences are not an estimate for actual integers. In multinomial sampling a proper subset of factors above the permitted length can receive fewer sampled points than its cutoff with positive probability. Charging the conditioned moments as exact would also use roughness without paying for it. Both defects matter.

## Redesign with genuine support

Use a common unknown law on full profiles of real factor bins and combine several roughness cutoffs $z/n$ at once. Each mark with bins $i$ has **sum of upper endpoints** $\sum (i+1)/n$ below the proposed available level $b$. A cutoff requires all bins at least $z$. On the full profile charge a single cap $h$ on its density, and weight each mark by its binomial count. The remaining linear sieve uses level $b-\sum t_i$ for the actual marked logarithms $t_i$. We apply upper and lower curve prices from [the earlier model](../g23/weighted/count.md). For the control, model all marks as having the same available $b$, even when its distribution proof is unavailable. Use the same full profile law at every cutoff. This permits signed combinations among the cutoffs. The program is a screen only, with midpoint integration on the marked cells, the convex upper volume on the full cells, a stated low-mass deletion threshold, and floating point optimization. It skips some rows with little remaining level. No solver output certifies an optimum or an inequality on primes.

At $n=60$, $b=.56,\ h=3.6$, allowing cutoffs 4 through 14 gave 3.45394189, the same as cutoff 4 alone on the reported screen. With $b=.57$ it gave 3.39457328. Even a price of 3.39 fails the scalar G35 comparison at $T=28$, where one would need less than $(11/3)(1-2.52/28)=3.33667$ before errors. At $b=.5$ with cap four the returned price is above 3.9. This includes no new beyond-half distribution proof, and no part of the discrete gain survives as a validated advance. Stop this redesign. Further mesh tuning would not supply the missing arithmetic justification.
