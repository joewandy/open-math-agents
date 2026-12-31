# Separating the contacts without discarding them

This step uses the *values* of the two multipliers at every contact. It would fail for a general graph with the same degree sequence. All bounds are for the scale and endpoints of [Core](Core.md). Write $E$ for the contacts left after pinning every row with only an empty choice as in [Lift](Lift.md). These are pairs with two remaining retained ends. Empty local catalogues are immediate rejections. Unary obligations are local and never contribute to this count.

## Result

One can mark at most

```math
10^8\,\frac{N\log\ell}{L^2\ell}                \tag{3}
```

contacts so that the unmarked graph on rows has connected components of size at most $N^{.01}$. All marks can be computed deterministically in polynomial time in $N$. The only joint search between components needs **one selected end per marked edge** for existence. This gives a bound

```math
\exp\big(O(N\log\ell/(L^2\ell))\big)
```

for the exact decision and minimum number of misses in the mass range (2) of Core, and for the grid decision throughout. It includes both assignments in that range. The number of ordinary bit choices saved does not make these assigned inputs practical.

## Cutting the large prime divisors of the multipliers

Mark contacts incident to additional rows, including all power rows, at cost at most $2N/L^{10}$. The ordinary rows remaining have $K_q<K_0$. For the following analysis discard from the graph, by **marking** their incident contacts, all remaining rows with $K_q<y$. One can make the cut without an irrational threshold. For instance, set

```math
Y=\left\lfloor\frac{su}{10^5 B_*}\right\rfloor ,
       \qquad z=\lfloor s/u^4\rfloor .
```

Use $Y$ in place of $y$ for this step. Then $Y\le y$, $K_0/Y<2\cdot10^{16}$, and at most $2N^{.11}$ contacts are marked here by the G23 numerator bound. Indeed the forbidden rows have already been pinned. From now on every multiplier $a$ on an edge has

```math
.139Y < a < K_0,\qquad K_0<L\ell^2,\qquad
           L/(10\ell^4)\le z\le 1.45L/\ell^4.
```

Mark a contact if either multiplier has a prime factor above $z$. For $r_0(a)=a/\varphi(a)$, the sum of $r_0(a)/a$ over the indicated interval is below $90$ by [G23](../g23/defect/contacts.md#two-elementary-bounds). For the multipliers having a prime factor above $z$ it is at most

```math
90\sum_{z<p\le K_0}\frac1{p-1}
                  \le 90\cdot100\,\frac{\log\ell}{\ell}.
```

Indeed write $a=pb$, use $r_0(pb)\le r_0(p)r_0(b)$ and the same bound with the ends divided by $p$. For the last inequality use $\pi(t)\le 2t/\log t$ from [G23](../g23/abundance/supports.md), partial summation, $\log z>\ell/2$ and $\log(K_0/z)<7\log\ell$. The two-form count with the increasing sign and either end paying gives at most $2\cdot10^7 N\log\ell/(L^2\ell)$ such edges. No independence of consecutive factorizations is used.

## Paths with small prime factors

A remaining edge from $q$ to $r$ has

```math
qa+\sigma=rb,\qquad \sigma=\pm1,\qquad
                qa,rb\in I.
```

Thus $|\log(r/q)-\log(a/b)|\le 8/N$, in either direction. Let $d=s^2$. Every endpoint reached in at most $d$ steps has logarithm within $8d/N$ of the starting logarithm plus the log of a product of the corresponding ratios. The error adds along the path. For each product there are at most $16d+1$ possible integer endpoints since successive integers through $N$ have log spacing at least $1/N$.

Every product has prime divisors in numerator and denominator at most $z$. Each signed exponent is bounded in magnitude by $d\log_2 K_0<2d\ell$. Hence every ball of radius $d$, including in any induced subgraph, has size bounded by

```math
(16d+1)(1+4d\ell)^z
                       <\exp(6L/\ell^3)<N^{.01}.
```

Here $\log(1+4d\ell)<3\ell$. This calculation counts possible endpoints. It does not assume the product is path independent or that a rational prime ratio identifies a unique path.

## From balls to components

On the remaining graph remove isolated rows as separate components. From any remaining vertex form balls in the current graph. The volume of a ball is the sum of current degrees of its vertices. For some $0\le j<d$ the next volume is at most $1+1/s$ times the current volume. Otherwise the last volume exceeds $(1+1/s)^d\ge\exp(s/2)$, whereas it is at most $2K_0 N^{.01}$ by the ball and degree bounds. A vertex on a crossing edge is in the next layer at the outer end, so the number of crossing edges is at most $1/s$ times the volume of the ball of radius $j$. Mark them. Remove that ball as one part and repeat. Each edge contributes at most twice to the sum of charged volumes. Thus the last markings number at most $2|E|/s$. The earlier bound $|E|<10^5N/L^2$ proves (3).

## Retaining the joint constraints

Exhaust all orientations of marked edges. For a fixed orientation each part needs only the imposed sites from those edges along with its original endpoint, unary and internal constraints. Solve the parts separately. Taking the union of their answers proves sufficiency. Necessity follows by recording an actual selected end of each marked edge. For minimum cardinality allow a third state waiving the edge for one unit and charge unary failures locally. These optima are additive at fixed exterior states. This is an exact decomposition even for higher-order conflicts within a part. An unconstrained choice of a different exterior state by each part would be invalid.

Each remaining ordinary part costs at most $2^{K_0 N^{.01}}$ times a polynomial by direct enumeration. Additional rows are single vertices costing at most $2^{N/L^{10}}$ times a polynomial. Both are absorbed into the claimed bound, as are polynomially many starts. In the narrow interval not certified by (2), the grid answer alone does not suffice. The [full sparse decision](Eliminate.md) keeps its separate bound there.
