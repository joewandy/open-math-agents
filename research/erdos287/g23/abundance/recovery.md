# Keeping every required pair while recovering the exact sum

This is the deterministic part of the counting result. Let $N,m,b$, the interval $I$, the prescribed endpoints and the required edges be as there. All estimates in the first construction apply starting at $L=\log N\ge4800$. An edge is just two consecutive sites of $I$. A bit is one at a selected site. We will also use

```math
W(S)=\sum_{n\in S}N/n,\qquad R(S)=W(S)/N.
```

## The preparation from G9

Use $t=\lfloor\log_2 N\rfloor,\ A=t^{19}<L^{20}$, where $\log_2$ is to base two, and $k=N/p$ for the length of an ordinary prime row. Let $T$ be the sites in the interval divisible by a prime $p>N/A$. A short pattern fixes these bits. Suppose some exact sum satisfies this pattern, the required endpoints and all required edges. In fact this paragraph only needs a sum on the grid of the least common multiple through $N^{.501}$.

We use the following output of the [G9 proof](../../notes/edge-mass.md#preparing-the-input-on-the-smaller-grid), stopping **before** the choice of the low and high words. In the notation below $Q$ divides the least common multiple through $\sqrt N$.

```math
D=Q\prod_{p\in\mathcal L}p,\qquad
   \mathcal L\subseteq\{p\text{ prime}:\sqrt N<p\le N/A\}.
```

There is a set $U$ with $D R(U)\in\mathbb Z$, still meeting the required edges, endpoint conditions and short pattern. Every site of $T$ is a nondivisor of $D$. Fewer than $201N/L^{14}$ other sites in $I$ are nondivisors. The [reserves of that proof](../../notes/edge-mass.md#making-the-final-correction-inexpensive) are as follows.

* The set $C$ of interior even divisors of $Q$ has size between $100N/L^{11}$ and $101N/L^{11}$. Put $w=R(C)\in[100/L^{11},303/L^{11}]$. Every point of $Q^{-1}\mathbb Z$ in $[w/3,2w/3]$ is attainable by a subset of $C$.
* Each $p\in\mathcal L$ has a pool $V_p$ of at most $L^9$ interior even sites $pj$ with $j\mid Q$, whose cofactor inverse subset sums cover every residue modulo $p$. Write $V=\bigcup V_p$, with $|V|\le N/L^{11}$. All these pools and $C$ are disjoint.
* Every neighboring nondivisor of $D$ at $V$ or $C$ is selected in $U$.

Here is why the preparation allows arbitrary required edges. Start with the given set, which may miss any of the other edges. The maximal additions on long rows can only improve coverage. The estimates on block losses and freezing only use maximality, congruences and the numerical upper bounds for the number of certain old omissions. They never need all old omissions to be isolated. In the directed correction mark the odd holes as there. A free even center has neither neighbor marked, with probability at least $1/16$, also if the center itself is absent. An originally absent center can only stay absent or be filled. At an originally present center a new omission requires all neighboring holes to divide the previous multiplier, and they are filled. This is precisely the rule used in the reverse steps. Recorded toggles stay disjoint and nonadjacent. A center failing the test in the terminal count still requires an actual blocking hole.
 The subsequent small-power corrections also make new holes only at interior even sites after filling the neighbors. No prescribed endpoint one is lost. The selected short pattern, including its zeros, is preserved for the same divisibility reasons as in G9. In particular the guarantee on neighboring nondivisors follows from the absence of new odd holes. These observations concern a preparation of the set on a grid. The low-mass extremum among ordinary covers in G9 need not be used for a pattern with adjacent zeros.

## The movable positions

In the first construction keep all nondivisors at their $U$ bits. The remaining sites either divide $Q$ or have the form $pj$, $p\in\mathcal L,\ j\mid Q$. This follows from $D$ and the fact that two primes above $\sqrt N$ have product greater than $N$.

In the second construction use the [shorter support lemma](supports.md) for $\ell=\log L\ge300$. It permits freeing most of $T$ above the shorter length cutoff $100x$. For those newly movable sites again $n=pj,\ j\mid Q$. Let $\mathcal M$ denote these additional prime labels with pools $J_p$ achieving every inverse residue. The additional pools are disjoint, interior, even and avoid every neighbor that is a nondivisor of $D$. The newly movable sites exclude all neighbors of $C\cup V$. All nondivisors still fixed keep their bits in $U$.

For either construction put $\mathcal P=\mathcal L\cup\mathcal M$, with $\mathcal M$ empty in the first, and call the union of the pools $J$, including $V$. Put $G=C\cup J$. Its members are all even. The sites of $G$ and both neighbors will be ones **before** the correction. This agrees with all fixed bits. We will never change a bit at either endpoint in the correction.

## Correcting relative to one reference

Let $D'=Q\prod_{p\in\mathcal P}p$. Then $D\mid D'$. For any assignment $Y$ on the movable sites, using the fixed bits of $U$ elsewhere and taking all of $G$, we have $D'R(Y)\in\mathbb Z$. Indeed only divisors of $D'$ change. This holds even when the fixed terms separately have denominators outside the grid. For a row $p$ put $s_p(Y)=\sum j^{-1}\pmod p$ over its selected **movable** sites. With $z=D'R(U)$ the identity is

```math
D'R(Y)\equiv z+(D'/p)(s_p(Y)-s_p(U))\pmod p.
```

Here $D'/p$ is a unit at $p$ and all other changes contribute zero. On a newly movable row $p\in\mathcal M$, $p\mid z$.

Thus one deletion subset in the pool at $p$ can enforce this congruence with zero left side. Fix one such answer for each residue target. The answers are independent and deleting their union takes $Y$ to a set on the $Q$ grid. If one site is added outside $G$, at most one answer can change. The absolute change of the **corrected** mass is at most

```math
8(1+L^{20})/N < w/6 ,
```

by the bounds on $k$ of the new rows, the original bound on $|V_p|$, and $L\ge4800$. There is no monotonicity requirement on corrected masses.

## A set of independent changes

Choose a separated set $P$ of movable interior sites outside $G$, at distance at least two from $G$ and from fixed sites, and with no consecutive members. Put $u=R(P)$. We use the sizes below.

| Pattern in use | $\vert G\vert $ at most | $\vert P\vert $ |
| --- | ---: | ---: |
| All short prime bits | $102N/L^{11}$ | $\lceil10^4N/L^{11}\rceil$ |
| Shorter support | $.1N/L$ | $\lceil10N/L\rceil$ |

The choice exists. The short sites have total reciprocal mass at most $.038h$ by [G9](../../notes/edge-mass.md#consequences-for-the-span) for $h=\log(b/m)$. Thus $|T|<.074N$. All other fixed sites before imposing the ones around $G$ cost at most $201N/L^{14}+2$ positions. Since $|I|>.618N$, excluding each forbidden site and its neighbors still leaves more than $.38N$ positions. Use the more numerous parity.

Define a background by imposing all the fixed nondivisor bits, the required endpoint ones, ones on and next to $G$, zeros on $P$, and ones next to $P$. Require just the specified edges in the remaining choices. This is feasible by setting every unassigned bit to one, using feasibility on the fixed bits. In either construction

```math
8|G|/N<u/8 .
```

For any such background of mass in $1-u/2+[-u/8,u/8]$, add the sites of $P$ one by one, computing the corrected masses above including the initial one. The first is below $1+w/2$ and the last above it, since $w<u/8$ and the pool deletions cost less than $u/8$. At first crossing the excess above one lies in $[w/3,2w/3]$ on the $Q$ grid. Remove a subset of $C$ of exactly this mass. Every deletion has both neighbors selected. The resulting set has sum exactly one and still meets every required edge and endpoint.

Distinct backgrounds give distinct exact sets. Indeed one recovers the background by clearing $P$ and restoring every member of $G$, without changing any other bit. This injective recovery is why the counting argument does not pay a binomial factor for the corrections.
