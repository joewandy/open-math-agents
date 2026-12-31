# How much room does the final mass adjustment actually need?

Let $L=\log N,\ \ell=\log L\ge300,\ .99N\le b\le N,\ .99\le h=\log(b/m)\le2.01$. We work with integers in $I=[m,b]$, write $R$ for reciprocal mass and take both endpoints selected. A word meets all adjacent pairs. Write $D_{17}$ for the fixed cubic multiplier. A grid word has $D_{17} R$ integral. An exact word has $R=1$.

Use the forbidden set $F$ and the parameter $y$ of the [short support construction](../abundance/supports.md). In particular

```math
y=\left\lfloor\frac{L\ell}{1000B}\right\rfloor,\qquad
 B=\sum_{\substack{w=1,2,4,\ldots\\ w\le\ell/8}}
    \frac{\log\#\{\text{distinct reciprocal subset sums on }(w/2,w]\}}{w}.
```

Here $\log 2\le B<1+\log\ell$. Use every prime $p>N/y$ for which no nonempty subset of the first $y$ reciprocal residues sums to zero modulo $p$. Place every multiple of those primes in $I$ into $F$. All grid words omit these sites by the prime row test, since these primes exceed $N^{.667}$ and their squares exceed $N$.

## The two endpoints of the mass range

Suppose at least one grid word exists. Among words omitting $F$, with **no other arithmetic conditions**, compute the minimum and maximum masses $r_-,r_+$ by a two-state recursion on the last bit. Then

* An exact word requires $r_-\le1\le r_+$.
* A grid word suffices to obtain an exact word if

```math
r_-\le1-2000/L,\qquad r_+\ge1+2000/L.          \tag{1}
```

In fact all integral targets $s$ between $r_-+2000/L$ and $r_+-2000/L$ work by the same proof. This includes the simpler sufficient margins $3000/L$ for target one. The point is the size of the interval one can certify while knowing **only forced zeros** in this mass test. When a full short pattern is supplied the [G9 result](../../notes/edge-mass.md) has a much smaller error.

Apply the two grid reductions through $P(.501)$, then the preparation and second [recovery construction](../abundance/recovery.md). These preliminary steps apply over the entire present span. For clarity, the cubic and local results both have the wider span for their grid conclusions. The preparation is the initial part of G9, whose only use of its mass margins is later. In the shorter support proof the locations of the extra pools lie between $.387N$ and $.95N$, within the interval since $.13N<m<.372N$. The bound on short contacts, the endpoint losses and the dilation estimate are unchanged. We use no central-span estimate for the mass or number of backgrounds.

We have a reference selection $U$, sites staying at their $U$ bits and movable sites. The fixed nondivisors other than $F$, together with the endpoints, cost at most

```math
80N/L+N/L+201N/L^{14}+2<82N/L
```

sites by the support and preparation results. The union $G$ of the final reserve and all prime correction pools has fewer than $.1N/L$ sites. The sites in $G$ and both neighbors are to be selected before correction, consistently with the fixed bits.

Start with each of the two extremal words. Restore the fixed bits. Fill each neighbor of a newly imposed zero, and fill all of $G$ and its neighbors. This is consistent since the fixed bits come from a word and the zeros on $F$ were already obeyed. Fewer than $246.3N/L$ sites change, each of mass below $8/N$, hence the change in either direction is below $1970.4/L$.

Join the two results through their union, adding then removing a single site at a time. All intermediate words meet every edge. At each stage apply the fixed answers to prime correction requests relative to $U$ from the recovery proof. They cost less than $8|G|/N$, and between successive corrected words the mass differs by less than $w/6$, where $w\le303/L^{11}$ is the mass of the final reserve. The corrected path starts below $1+w/2$ and ends above it, by (1). At first crossing, the excess over one is on the final grid and in $[w/3,2w/3]$. Delete the corresponding subset of the reserve. This gives an exact word by the same recovery proof, including the neighbor and endpoint checks.

## The narrow end, with a numerical error

For all these intervals

```math
|R(F)-h\log y/L|\le 100/L .                          \tag{2}
```

Here are details of the constant in the weighted estimate. First include all primes $p>N/y$. This adds at most $N^{.11}$ sites by the support proof, of total mass less than $1/L$. Different primes give disjoint sites. For each $1\le j\le .12y$, all primes with $pj\in I$ automatically qualify. Their reciprocal sum differs from $h/L$ by less than $20\ell/L^2$. Indeed the log of a prime in the interval is between $L-2\ell$ and $L$, since $\log y<1.1\ell$. Integrating $1/v$ against $d\vartheta(v)$ between $m/j$ and $b/j$ gives $h$ to within $(2+h)/(2(L-2\ell))$, using [the same prime estimate](../abundance/supports.md). This applies also at the left limit. Divide by the log bounds.

Multiply each reciprocal sum by $1/j$. The harmonic sum through $.12y$ differs from $\log y$ by less than 3, and the summed error from the prime estimate is smaller than $1/L$. For $.12y< j\le y$ the same prime estimate for the full interval bounds the contribution by $3/(jL)$, of total below $10/L$. This proves (2).

Since all sites outside $F$ may be used for the elementary maximum, and $h\le R(I)\le h+8/N$, we have

```math
|r_+-h(1-\log y/L)|\le101/L .
```

For the minimum start with the cheaper parity, add endpoints and impose the zeros in $F$, filling their neighbors. This costs at most $16/N+16|F|/N$ above $R(I)/2$. Here $F$ is consistent by the grid hypothesis, and $|F|\le NR(F)$. In particular $r_-\le1-2000/L$ for $h\le1.92$.

Thus a necessary condition for an exact word is

```math
h\ge 1+(\log y-102)/L ,
```

and **a grid word suffices** whenever

```math
1+(\log y+2200)/L\le h\le1.92 .                   \tag{3}
```

For the second assertion the cross term $(\log y+2200)\log y/L$ is below one. The two numerical bounds locate the contribution of mass to the narrow end within $2302/L$, even though the grid test itself may fail on every such interval. Since
$\log y=\ell+\log\ell-\log B-\log1000+O(1/y)$,
this includes a growing second term after $\ell$. No attainability of a grid word at the threshold is implied.

## Verification scope

The Lean proof verifies the finite implication with $2000/L$ in (1), and the direct $3000/L$ corollary, from the prepared reference and explicit correction data. It proves the two-state calculation and attainment, and can use an arbitrary list of required edges. The prime estimates, preparation for every interval, and (2) and (3) here are on paper.
