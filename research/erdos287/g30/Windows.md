# Nearly optimal cost inside an explicit range

**Paper result.** Here are the assumptions and quantifiers. We use [the shorter interval and count](Count.md), which in turn use estimates inside Chen's preprint. For the lower bound about actual lists we additionally use two reserve results from [G28](../g28/d/Return.md#2-two-reserves-that-avoid-the-pins). We give a separate lower bound for prime certificates without those reserves.

Take a real $U$ with $\ell=\log\log U\ge 10^{14}$. Put $L=\log U,\ D=L^{1/20000000},\ W=\log D\ge5\,000\,000$. Use natural logs. In $[U/D,U]$, remove up to five blocks of at most nine adjacent cells each as in [Spacing](Spacing.md), this time using the families of [Count, (1)](Count.md). Use cells open on the left and closed on the right, adding $U/D$ to the bottom cell. Keep every remaining integer. The [flexible choice of intervals](Sharp.md) lowers the exceptional length below 3.128 with a somewhat larger error in the cost. Here the surviving set is a union of at most six runs of combined log length $\mu>W-45$. Always measure the log length of the real runs before rounding.

Let $\tau_m$ count the fewest specified positions such that **each** list of distinct denominators above one summing reciprocally to one with maximum in these runs misses at least $m$ of the specified adjacent pairs inside its own span. The list is allowed to start anywhere. Let $\kappa_m$ count the fewest certificates in [Cost, (2)](Cost.md#what-counts-as-a-certificate) with all sites and prime labels distinct, covering each surviving integer at least $m$ times. We prove, simultaneously for
$1\le m\le\lfloor U/L^{1101}\rfloor$,

```math
\boxed{\quad m(\mu-7)\ \le\ \tau_m\ \le\ \kappa_m\
                   \le\ m(\mu+34).\quad}                         \tag{1}
```

In particular the gap between the upper and lower bounds is at most $41m$, less than nine parts per million of the lower bound. The same erased blocks work for every $m$. This accuracy concerns the **cost on the retained set**. It says nothing about the proportion of integers in the erased blocks or whether their maxima could admit a counterexample.

For each surviving cap and any one subset of a span having full harmonic mass at least one, the construction guarantees at least $m$ missed specified pairs plus failed prime tests in total. This is the one-word argument in Spacing, with the prime tests computed at the actual cap. For the upper bound the **one** collection is fixed across the entire surviving set.

## The upper bound

Put $Q=\lfloor U/L^{1100}\rfloor$ and $T=D^{1/4}$. At any uncovered integer $y$ in a run choose a collection of $Q$ certificates covering $y$, with primes and sites distinct within the collection, maximizing their common right end. Write $F(y)$ for that end plus one. Every possible end is an integer less than $ey$, and more precisely $F(y)\le e(y-1)+1<ey$. The good cell condition gives a collection covering through the top of the cell. Thus $F(y)>y$, and a maximizing collection exists.

Start at the first integer of each run, iterate $y\mapsto F(y)$ and stop upon passing the run. There is at most **one starting point per cell**. No assumption of a uniform prime theorem for all large maxima is made in this argument. Denote the step loss by $b_y=1-\log(F(y)/y)\in[0,1]$. We claim

```math
\sum b_y<28                             \tag{2}
```

over all runs together.

For $40/T\le h\le1$ and $b_y\ge h$, the distance interval

```math
[t_y,(1+h/4)t_y],\qquad t_y=(1+5/T)U/y
```

cannot supply the family in Count. Indeed every position in such an output satisfies $z+1\le y$ and

```math
z/y\ge(1-2/T)/((1+5/T)(1+h/4))\ge e^{-h/2}.
```

The negative log is at most $9/T+h/4<h/2$. The arithmetic caps exceed $eU$ before subtracting one, so $F(y)>ez$ for the smallest position in that whole collection. This contradicts $b_y\ge h$.

At most five left ends can be taken with successive ratios at least $R_h=2+8/h$. Otherwise the same copying argument as in Spacing, with previous span at most $ht_y/8$, yields 64 points with every distance forbidden. The largest distance is at most $(1+h/4)(1+5/T)D<64D$. Greedily removing the ends from each least remaining $t$ through $R_ht$ therefore gives at most five groups. Since each cell contributes at most one start, any such group has at most $2+\log R_h/\log r$ members, allowing the two boundary cells. Hence

```math
\sum b_y=\int_0^1\#\{y:b_y\ge h\}\,dh
 \le\frac{40\lceil W/\log r\rceil}{T}
       +5\left(2+\frac{1+\log10}{.999}\right)<28 .
```

Here the finite sum counts starting points only, $R_h\le10/h$, $\log10<2.31$, and the first term is below one by $T=e^{W/4}$. This proves (2).

Telescoping the log advances within a run costs its log length plus at most one for the last overshoot. Thus the number of steps is at most $\mu+6+28$. At each step keep $m$ pairs, discarding any that reuse a prime or site kept earlier. Each previously kept pair forbids at most four of the new pairs, and $4m\lceil W/\log r\rceil+m<Q$ since $L=e^\ell$. This preserves all end guarantees simultaneously and proves the upper bound. The middle inequality follows directly from the mass and prime tests.

For comparison the direct lower bound on $\kappa_m$ is $m(\mu-6D/U)$. Each certificate covers integer reciprocals of total at most $\sum_{z<j\le ez}1/j\le1$. The sum of $1/j$ in each real run of lower endpoint $x$ is at least its log length minus $1/x$, by integration from the first integer strictly above $x$. This also holds for a run with no integers, by the bound on its width.

## Why genuine lists require almost as many positions

We give the effective substitute for Croot's asymptotic result used in [Cost](Cost.md). **Every** interval $(x,x\exp(1+1/W)]$ contained in the window supports an exact sum wholly inside it. Its last term need not equal the upper endpoint.

Write $N=\lfloor x\exp(1+1/W)\rfloor,\ a=\lfloor x\rfloor+1,\ \lambda=\log N,\ \nu=\log\lambda,\ B=\lfloor\sqrt N\rfloor,\ C=\operatorname{lcm}(1,\ldots,B)$. Then $\lambda\ge L-W>L/2,\ \ell-1<\nu\le\ell$, $N/4<a<N/2$ and

```math
\log(N/a)\ge 1+1/W-4/x>1+1/(2W).
```

We use **no** prescribed endpoints, and make the following explicit estimate so that the unknown onset of an asymptotic formula cannot enter.

Use [G28's two reserves](../g28/d/Return.md#2-two-reserves-that-avoid-the-pins) with no marked rows or sites. They are wholly above $N/2$. The grid reserve $C_1$ consists of divisors of $C$, has mass $N^{-.12}\le w\le2N^{-.095}$, and can supply any grid value in $[w/3,2w/3]$ by deletion. For each prime $B<p\le N/H$ with $H=5\cdot10^{11}\lambda\nu^6$, the reserve $J_p$ on its multiples can correct every residue by deletion. Their union $J$ has mass below $.02/(\lambda\nu^2)$. We only need these construction bounds from G28. Its fixed $.36N$ start guarantee alone would be too early.

Remove all sites carrying a proper prime power above $B$, and all multiples of primes above $N/H$. Neither reserve is removed. The first cost is at most $4\lambda^2 N^{-1/4}$ by the [G28 cardinality estimate](../g28/d/Return.md#3-one-path-to-exact-mass). For the second use $\log H\le2\nu$ and count at most

```math
\sum_{j\le H}\pi(N/j)\le\frac{8N}{\lambda}(1+\log H)
```

sites. Indeed $\pi(y)\le4y/\log y$ here follows by splitting at $\sqrt y$ and using the prime log bound of [G28](../g28/Reach.md) on the upper part. Thus the second mass cost is at most $32(1+\log H)/\lambda$. The two costs, the mass of $J$, and $w$ together are below $1/(2W)$, for example each is below $1/(10W)$ using $\lambda>e^\ell/2,\ N=e^\lambda,\ \ell\ge10^{14}$.

Start with both reserves, insert each other available denominator once, and at **every** step including the initial one recompute a deletion from each $J_p$ so the selected row has zero inverse sum modulo $p$. Use a fixed rule for identical inputs. Distinct such rows cannot intersect, and their cofactors divide $C$. All other surviving sites divide $C$. Thus every corrected sum belongs to $C^{-1}\mathbb Z$. It starts below one and ends above $1+w$, by the preceding estimates and $\sum_{a\le j\le N}1/j\ge\log(N/a)$. A single addition changes at most one row correction and the upward jump is at most $4/N+4/\sqrt N<w/6$. At the first crossing of $1+w/2$, delete the exact excess from $C_1$. The result has sum one in the specified interval.

Partition each retained run from its left end into such disjoint intervals of log length $1+1/W$, dropping the final partial interval. This gives at least $\mu/(1+1/W)-6\ge\mu-7$ disjoint exact lists. No missed pair internal to one span can occur inside another. Each list needs $m$ specified positions of its own. This proves the lower bound for $\tau_m$.

## What this does and does not establish

At $\log\log U=10^{14}$ the whole window lies far above the continuous endpoint in [Frontier](Frontier.md) and far below even [G23's proposed upper cutoff](../g23/weighted/README.md). This gives a comparison of scales, not a claim that every integer was previously unresolved. The same argument holds at all larger $U$. The interval occupied by a particular surviving run can be enormous even when no algorithm here locates it. Excluding **all** remaining maxima requires control at exceptional locations and at lower scales. The first is an issue even in the presence of a very large count of pairs.
