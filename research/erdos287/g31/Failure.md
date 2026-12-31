# Counting failures at the G22 centres

**Decision.** The larger population allowance survives a direct check. A bound of 20 per cent would suffice on the registered population at every remaining maximum. No such failure bound has been proved. Here is the exact missing estimate for the proposed moment approach, and what the common-list version would have to improve.

## Population and an explicit upper bound

Only in this note use the G22 notation with the proposed cap $M$ in place of $B$. Set

```math
L=\log M>9340,\quad N=\lfloor4.08L\rfloor+1,\quad X=M/N,\quad
 H=X/5,\quad T=H/L .
```

These $N,T$ differ from the notation of the precision result. Let $V$ consist of the integers in $(X,1.2X]$ free of prime factors at most $z=M^{1/8}$, and $P$ the primes there. As $L-\log N>.9985L$, the prime bounds of [Rosser and Schoenfeld, 1962, (3.2), (3.5), (3.6)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) give

```math
|P|\ge X L^{-1}(1.2-(1+1.5/(.9985L))/.9985)>.99T,\qquad P\subseteq V.
```

The old estimate was $8.01T$ for $V$. Keep the same sifting primes but use **all squarefree products of them up to $z^3$**. Denote this set by $\mathcal D$, put $G=\sum_{d\in\mathcal D}1/\varphi(d)$. We have

```math
|V|\le H/G+z^6 .
```

Indeed choose $\lambda_d$ by inversion of $\sum_{d\in\mathcal D,\ r\mid d}\lambda_d/d=\mu(r)/(G\varphi(r))$ on the divisor-closed support. Then $\lambda_1=1$ and

```math
|\lambda_d|=\frac{d}{G\varphi(d)}
   \sum_{s\in\mathcal D,\ s\le z^3/d,\ (s,d)=1}1/\varphi(s)\le1.
```

All $us$ with $u\mid d$ lie in the support and are different. Sum the square of $\sum_{d\mid h}\lambda_d$ over the interval. On $V$ it is one. Expanding $\gcd(d,e)=\sum_{r\mid d,e}\varphi(r)$ gives the main coefficient $1/G$, and the total rounding cost is at most $|\mathcal D|^2$. Giving weight to a prime between $z$ and $z^3$ here would invalidate the majorization.

Let $w=\log z=L/8$. The sum of reciprocals of all integers with radical $d$ is $1/\varphi(d)$. Hence $G$ dominates the harmonic sum through $z^3$ with prime factors restricted to $z$. Remove a union bound over larger prime factors from the unrestricted harmonic sum. By [Theorems 5 and 6 on page 70](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7),

```math
\begin{aligned}
 G&\ge 3w-\sum_{z<p\le z^3}(1+3w-\log p)/p\\
  &\ge 3w-(1+3w)(\log 3+1/w^2)+2w-1/w>1.70w .
\end{aligned}
```

For the prime logarithm sum the two endpoint errors total at most $2/(3w)$. For the reciprocal sum they total at most $5/(9w^2)$. The last inequality follows from $\log3<1.099,\ w>1167$. Also $z^6/T=5NL e^{-L/4}<.01$, by $N\le5L$ and monotonicity. Thus

```math
|V|<4.72T.                             \tag{12}
```

In particular more than $20.97\%$ of the population is prime. The gain here is in the certified sufficient allowance. It does not count a single successful neighbour.

## Every prime centre outside the charge fails in one common list

For $h\in V$ take labels $(a,b,e)$ as in the plan, $.4N\le a\le.8N,\ 1\le b\le.32N,\ e=\pm1$. Count $k=(ah+e)/b$ when integral and free of prime factors at most $M^{1/5}$. Let $R,C$ count respectively these labels and the composite ones. Every $k$ is above $1.2X$ and below $M$. A prime neighbour is counted, and $F=R-C$ is exactly G22's number. There is no factorization oracle hidden in this identity.

Given $a,e,h$, the part of $ah+e$ made of primes at most $M^{1/5}$, including their powers, must equal $b$ since $b<M^{1/5}$. This proves uniqueness. Different $a,e$ cannot have a common surviving prime factor, since it would divide the nonzero determinant $a'e-ae'$ of absolute value at most $2N$. That determinant is zero only at identical $a,e$. All composites have two to four prime factors counted with multiplicity.

Any actual counterexample at maximum $M$ has first site $A\le M/\mathrm e+1<.37M$, by the full harmonic mass. It induces one word on $[A,M]$, containing both ends, covering all pairs and satisfying each cleared top-row equation. The G22 collective estimate, on paper, bounds by $M^{.99}$ the number of adjacent starts touching any nonempty legal prime row above $X$, even allowing the larger cutoff there. It concerns all starts, including boundary cases, and charges only **nonempty** legal rows. We use the weaker constant cutoff of (12).

Charge a prime $h\in P$ if some tested $ah$ is selected or if $F(h)>0$. In the first case use the edge starting at $ah$. In the second choose one success and use the edge between $ah$ and $ah+e=bk$. Both positions and all other tested neighbours lie in the span. In the second case at least one end is selected, hence the edge again meets a nonempty legal row above $X$. Each edge can receive at most two distinct centres, since each end supports at most one prime above $X>\sqrt M$. Thus fewer than $2M^{.99}$ centres are charged.

Every uncharged prime has $R=C$, **all** tested $ah$ omitted, and **both** adjacent sites selected for every $a$, in this one word. Their number is greater than $.95T$, since $2M^{.99}/T=10NL e^{-.01L}<.04$. This is a forward implication.

For a fixed eligible $A$, compare the number $Z$ of all failures in $V$, the number $Z_1(A)$ whose entire individual demand is feasible, and the maximum $Z_*(A)$ jointly feasible. Feasibility here retains endpoints, the exterior zeros, the forced bits, path coverage and the full masks on the retained top rows. On partially fixed bits require that the minimum and maximum harmonic masses among path completions bracket one. These extrema are computed by a two-state scan for the last bit, using a common clearing denominator. At each step extend by a permitted bit, exclude a second zero and add that site's exact weight on inclusion. For the arithmetic rows one must choose the same mask at **all** contacts. No equality of the mass is required. One can use more rows or refine a bracket after a mask choice provided one keeps the forward implication. Thus

```math
Z\ge Z_1(A)\ge Z_*(A)>.95T
```

at the actual start of any counterexample. The two right counts need not be large at other starts. When the relaxed family is empty use zero as a counting convention, and prove emptiness independently. In particular $Z\le .20|V|\le .944T$ would suffice uniformly. The original 10 per cent target also suffices. We have no upper bound of that size for any of the three counts at all required starts.

## Exact comparison with the tail proposal

Use the uniform law on $V$. For a common threshold $t$, or one fixed per stratum from specified local data,

```math
\Pr(R<t)+\Pr(C\ge t)=1-\Pr(C<t\le R)\ \ge\ \Pr(C=R).
```

The two bad events are disjoint. A successful centre can be lost because its interval $(C,R]$ misses the chosen threshold. Optimizing a constant threshold is exactly finding the largest overlap of these intervals. Choosing $t=C+1$ separately after classifying every centre gives equality and merely asks for the unknown failure count again.

As a concrete loss, take $R=(1,2,1,2)$. With $C=(0,1,0,1)$ there are no failures. With $C=(1,0,0,1)$ there is one, which can be placed on the only labelled prime centre. Both marginals and both common-threshold curves are identical. A single threshold certifies at most two successes. Repeat this example as often as desired. These are abstract count tables, not constructed prime patterns. They do not rule out a proof of the proposed sufficient inequality from true arithmetic.

Here is a checkable quantitative objective for a second-moment attempt. Write $\Delta=\mathbb E R-\mathbb E C>0$, $s_R,s_C$ for the respective standard deviations. The one-sided variance bound applied to $F$ gives

```math
\Pr(F=0)\le
 \frac{(s_R+s_C)^2}{(s_R+s_C)^2+\Delta^2}.
```

Indeed Cauchy-Schwarz applied to $F1_{F>0}$ gives the bound with ${\rm Var}(F)$, and the triangle inequality bounds its square root. Hence $s_R+s_C\le\Delta/2$ suffices for 20 per cent. For separate tails, applying the ordinary squared-deviation bound on opposite sides of a common threshold between the two means gives the sufficient bound $(s_R^{2/3}+s_C^{2/3})^3/\Delta^2$ by minimizing over that threshold, with the limiting convention at zero variance. The latter bound must itself be at most .20 to certify the same target by that calculation.

To get the variance of $C$, for example, one needs its mean and the average of $C(C-1)$. The latter counts ordered pairs of surviving composites. Write $k_i$ as an ordered nondecreasing product of two to four primes above $M^{1/5}$. The exact count before normalization is the sum over distinct labels of solutions of

```math
a_2 b_1 k_1-a_1 b_2 k_2=a_2e_1-a_1e_2\ne0,\qquad
                 (b_1k_1-e_1)/a_1\in V .
```

The original ranges and signs are required. Conversely each solution with those conditions reconstructs the common integer $h$ and both labels. Summing separately over unrestricted $k_i$ loses the equation. Splitting by a prime divisor leaves the remaining factors linked by the very same shifted equation. Even the part with two factors on each side is a weighted correlation with two multipliers and a further sifting condition. [Evans, Correlations of almost primes, Theorem 1.1](https://doi.org/10.1017/S0305004122000251) treats a restricted factor range for almost all ordinary shifts in an averaging range. It gives no such uniform bound with the centre condition by direct substitution. We claim no impossibility of a new switching argument.

There is also a limitation on translating these composites to very short rows. With two different prime factors, every prime power dividing $k$ is at most $M^{4/5}$. The cofactor $b$ is coprime to $k$ and smaller than $M^{1/5}$. So no power above $M^{4/5}$ sees the site $bk$ itself. Pure prime powers among the composite survivors cost $O(N^2\sqrt M L)=o(M^{.99})$ labels over the entire experiment, since each such value and label fixes $h$. This concerns only tested survivors. The untested neighbours can still touch a very short row.

## Stopping decisions

A forbidden-set cut $\sum_{i\in E} y_i\le |E|-1$ for a group of size at least two admits every $y_i=1/2$, even with all such cuts together. On a universe of at least $1.9T$ remaining failures this relaxation cannot by itself certify a bound below $.95T$. Dropping the hypothesis on universe size, or including true singleton restrictions, changes this statement. A joint failure at a common centre cannot be ruled out by the number of incidents alone.

The arithmetic branch stops at the linked two-product average and the required numerical saving. The elementary projections do not give it. The simultaneous branch retains true positions and necessary mass but has no certified joint ceiling. The scale theorem [describes when very accurate mass and many prime tests can be restored anyway](Consequences.md). The sparse high powers there are arbitrary inside their stated size bound. Applying it to full G22 demands would require checking which pins and contacts they actually fix, and it is asymptotic. We do not infer feasibility at every remaining maximum, or failure of all possible counting methods.
