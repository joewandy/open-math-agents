# G34 · A gap at a specified attainable maximum

**For every positive integer $r$ for which $M=9\cdot3769^r$ has $\log\log\log M\ge300$, there is a list ending at $M$ with reciprocal sum one, and every such list has a successive difference at least three.** Here a list is a strictly increasing sequence of at least two integers greater than 1. All logarithms are natural. This theorem is a written argument using explicit classical estimates. See the formal scope for the parts checked by the kernel.

One specific maximum, fixed without running a search, is

```math
M_* = 9\cdot3769^{r_*},\qquad
 r_*=\left\lceil\frac{\exp(\exp(300))}{\log 3769}\right\rceil .
```

Its logarithm is between $\exp(\exp(300))$ and $\exp(\exp(300))+\log(9\cdot3769)$. In particular $300\le\log\log\log M_*<301$. The theorem also covers every integer exponent in that band.

## 1. Where the prime argument enters

At **every** integer cap $M$ at this scale there are consecutive integers $z,z+1$ with

```math
\frac{.98}{4.0001}M < z< z+1\le M                       \tag{1}
```

that are both absent from every exact reciprocal sum supported on $[2,M]$. The same pair works for all these sums. Consequently a list ending at this particular $M$ and starting at or below $.244M$ has a successive difference at least three. The last term is selected, so it lies strictly above the absent pair. Take the last selected term below the pair and the first above it.

To prove (1), choose the [five groups of integer affine forms](Sample.md) at this cap. Use the **same** $n$ in each of them. The [group-dependent scores and comparison inequalities](Scores.md), [transfer to the actual divisor sums](Estimates.md) and [evaluation of the integrals](Rates.md) give, in the notation there,

```math
[2S_1H-H^2]\ \ge 4.1170
         \ >\ 1.0760+3.0390\ \ge [D_1+U_1].
```

If all prime hits at each sample point were in one group, Cauchy's inequality would give the reverse comparison. Thus two forms with indices $i,j$ in different groups, $g_i<g_j$, take prime values $p,q$ at a common sample point. Let $\Delta=h_j-h_i$. We have

```math
.9999S<\Delta<4.0001S,\quad \Delta\mid d_i,\ \Delta\mid d_j,\qquad
 z=\frac{Dn+u+h_i}{\Delta}=\frac{d_i}{\Delta}p,\quad
 z+1=\frac{Dn+u+h_j}{\Delta}=\frac{d_j}{\Delta}q.
```

The bounds on $Dn$ and on $u+h_j$ give (1), since $.9901<.9999$.

Each prime hit $p$ here satisfies $p^2>M$ and $m!\,m<p$ for $m=\lfloor M/p\rfloor$. If an exact sum used any multiple of $p$, multiply the identity by $p$ and reduce at $p$. The sum of the inverses of the selected cofactors $j\le m$ must vanish modulo $p$. Multiplying by $m!$ gives a positive integer at most $m!\,m<p$, impossible. Apply the same argument to $q$. This proves (1).

## 2. How to force an early entry at a given cap

More generally put $M=Cp^r$ with $p>C$ prime, $r\ge1$. The selected cofactors of $p^r$ must be a set

```math
C\in A\subseteq\{1,\ldots,C\},\qquad
                       \sum_{j\in A}1/j\equiv0\bmod p.             \tag{2}
```

Indeed after multiplying the exact sum by $p^r$ all the other terms have positive valuation at $p$. If there is no such set the maximum is unattainable. If there is one, put $f=\max_A\min A$. Every list ending there starts at or before $fp^r$. Hence, at this scale, **$f/C\le .244$ suffices for safety at a prescribed maximum**. This conclusion uses only necessity in (2). The paper [G28 endpoint theorem, equation (2)](../g28/Optimal.md#2-computing-the-part-of-the-endpoint-bound-relevant-to-coverage) additionally gives existence and the exact latest start $fp^r$ under these conditions. The example below does not need that existence theorem.

Take $C=9$ and $p=3769$, prime by trial division through 61. In units of $1/2520$,

```math
\sum_{j=3}^9 2520/j=3349<3769,\qquad
          \sum_{j\in\{2,4,5,6,7,8,9\}}2520/j=3769 .
```

The final cofactor 9 must be present. No nonempty subset of $3,\ldots,9$ has numerator divisible by $p$. Therefore $f=2$, giving the required start bound $2M/9<.24M$. This finishes the universal assertion at that maximum.

For direct attainment, for a finite set $A$ write $kA=\{ka:a\in A\}$. Use the union of

```math
\{2,3,8,28,180\},\quad
 p^j\{1,3,7,90,126\}\quad(1\le j<r),\qquad
 p^r\{2,4,5,6,7,8,9\}.
```

These packets are strictly separated. Their unscaled numerators over 2520 are $2519,p-1,p$. The total numerator after scaling is

```math
2519+(p-1)\sum_{j=1}^{r-1}p^{-j}+p^{1-r}=2520 .
```

The largest denominator is exactly $9p^r$.

## 3. Scope of the gain

G33 locates a safe block within each doubling interval and gives a pair above $.98M/5.0001$ at a given cap. The block and the alternative between two maxima leave an individual specified maximum undecided in general. Even a start bound $M/5$ leaves a real gap in the deduction here. By G28, lists starting at $2M/9$ actually exist at this scale. Neither those lists nor the constructed list starting at 2 are claimed to be candidates without gaps. The comparison is about what follows from the stated criteria, with no claim of historical priority or that a particular unknown G33 block avoids $M_*$.

The lower bound in (1) is still below $M/e$. A general exact sum can start too late for this argument. The theorem does not resolve all maxima, supply a counterexample or extend the known continuous lower endpoint of Erdős 287.
