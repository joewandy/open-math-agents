# How many fixed pairs are necessary and sufficient?

**Theorem on paper.** Write $\log$ for the natural logarithm. Fix $C>0$. Uniformly for integers $A\le U$ with $U/A\le(\log U)^C$, as $U\to\infty$,

```math
\boxed{\displaystyle
     \log(U/A)-O(1)\ \le\ \tau(A,U)\ \le\ \kappa(A,U)\
                  \le\ \log(U/A)+O_C(1).}                         \tag{1}
```

Here $\tau$ is the fewest fixed positions $z$ needed so that **every** exact list with maximum in $[A,U]$ misses at least one of the specified pairs $z,z+1$ inside its own span. The positions are chosen before seeing the list. Different lists may miss different pairs. The more restrictive $\kappa$ counts ordinary prime certificates covering the whole integer interval, defined below. [A stronger version](#all-larger-ratios-with-many-specified-misses) covers arbitrarily wide intervals and many specified misses per list. The later quantity $\kappa_1$ adds global disjointness. Use infinity if the requirement is impossible and zero for an empty family of lists in the definition of $\tau$.

For example, over a factor $(\log U)^{10}$ the cost is $10\log\log U$ up to a bounded error, even if one allows the best possible choice of positions after knowing all the exact lists. This counts **specified positions**, quite different from the number of missed pairs in any one list. The upper bound uses the already established uniform G21 supply at very large maxima. The onset in (1) is ineffective here. This proof does not eliminate any particular remaining maximum.

## The lower bound needs actual sums

By [Croot, main theorem](https://arxiv.org/pdf/math/9904181v1#page=1), for every large integer $n$ there is a sum of distinct unit fractions equal to one with denominators in

```math
(n,(e+O(\log\log n/\log n))n].
```

Take $L=\log U,\ \ell=\log L,\ W=\log(U/A)$. Throughout this range a single factor $b=e+c_0\ell/L$ works for a sufficiently large absolute $c_0$, since $\log A\ge L-C\ell\ge L/2$. Start at $n_0=A$, and let $n_{j+1}=\lfloor b n_j\rfloor$. The first $\lfloor W/\log b\rfloor$ **disjoint** intervals $(n_j,n_{j+1}]$ lie in $[A,U]$. Choose one exact list from each. No position inside one such span can be inside another. Thus

```math
\tau\ge \lfloor W/\log b\rfloor\ge W-1-O_C(\ell^2/L).
```

An argument using only the width of a certificate would have bounded $\kappa$ without answering this question about actual lists.

## What counts as a certificate

Pick $z\ge1$, primes $p\mid z,\ q\mid z+1$, and a positive integer $R$ with $R\,R!<\min(p,q)$. Pay for one position. Its usable integer interval is

```math
z+1\ \le M\ \le\ \min(\lfloor e z\rfloor,Rp-1,Rq-1).
                                                               \tag{2}
```

Both prime rows are empty in every exact list through the stated cap. For example, cofactors are below $R<p$, their selected reciprocals must add to zero modulo $p$, and a nonempty sum cleared by $R!$ is in $[1,R\,R!]$. The same argument holds for the top-row tests of the integer relaxation. Since $M<ez$ (irrationality of $e$), even the whole tail after $z$ has mass less than one. The span must contain the pair. This proves $\tau\le\kappa$. Equation (2) never uses two different assignments for the same list.

At the first uncovered integer $y$, let $F(y)$ be one plus the largest right endpoint in (2) over all certificates with $z+1\le y$. We will only use this when progress is guaranteed. The possible ends are integers bounded above, so a maximum exists. Always $F(y)\le e(y-1)+1<ey$. We need an upper bound on the **sum** of the losses $1-\log(F(y)/y)$ as this choice is repeated.

## A uniform small step from G21

For all sufficiently large $y$,

```math
F(y)\ \ge (1+10^{-5})y .                 \tag{3}
```

Here a margin in the **proof** of G21 matters. Its public inequality $z<M$ alone would not give a step of fixed relative size. Apply the construction at $M=\lfloor(1+10^{-5})y\rfloor$, above the G21 threshold. In from_blocks and large_pair, with the notation there, the very same pair has

```math
\Delta(z+1)=Dn+a_j,\quad 10000\Delta\ge389999S,\quad
 1000Dn\le38999SM,\quad 10000a_j\le10000D<M,\quad S\ge1.
```

Thus $z+1<389991M/389999<y$. Also $389970M<1060001z$, so $M<ez$, and $M<Rp,Rq,\ R^2 R!<M$ imply $R\,R!<p,q$. This uses (2) through $M$ with no extrapolation of the arithmetic cap. Now $F(y)\ge M+1$, proving (3).

## Accurately placed pairs from Maynard's theorem

This step uses [Maynard, Theorem 3.4](https://arxiv.org/pdf/1405.2593v2#page=3) for two simultaneous primes and $\epsilon=1/12$. Fix the corresponding number $k$ of forms. The following argument needs no specified pair of labels and no explicit upper bound for $k$. Set

```math
\beta=1/(100 k^3),\qquad D=L^\beta,\qquad S=D^4 .
```

The letters $D,S$ here describe a new construction. For **any** $k$ points with all positive pairwise distances between 1 and $2D$, some distance $d$ and position $z$ satisfy

```math
(1-2/D)U\le dz,\qquad d(z+1)\le(1+5/D)U,                       \tag{4}
```

with primes and a row cap as in (2) reaching past $eU$ on the arithmetic side. All statements in this paragraph hold for sufficiently large $U$, uniformly in the points.

Here are details verifying that the intended distances can be used. Adapt the [G22 placement](../g22/windows/supply.md). Translate and order the points, $0=x_0<\cdots<x_{k-1}\le2D$. Choose integers $h_i\in[Sx_i,Sx_i+S/D]$. Fix $P>10k^4$. For primes $p\le P$, put $n_p=\lceil k/(p-1)\rceil$ and prescribe $h_i=(r+1)p^t\bmod p^{n_p}$ where $i=(p-1)t+r,\ 0\le r<p-1$. The valuation of any difference is the smaller of the two valuations, also when equal because the unit parts then differ modulo $p$. The total modulus $C_0=\prod_{p\le P}p^{n_p}$ is fixed.

Each progression has at least $m\gg_k D^3$ choices, all in $[0,H]$ for $H=3D^5$ (take $P$ fixed in terms of $k$). Choose independently and uniformly. For two distinct edges and a prime $p>P$, the chance that both differences vanish modulo $p$ is at most $(1/p+1/m)^2$, by conditioning on all but one private endpoint of each edge. The sum over $P<p\le H$ is at most $1/P+2(1+\log H)/m+H/m^2$. Even after multiplying by the number of edge pairs this is less than one for large $U$.

Hence each large prime dividing a difference belongs to only one edge. Take $u>0$ divisible by $C_0$ and congruent to $-h_i$ modulo each such prime power exactly dividing $h_j-h_i$. The moduli are coprime, so $u\le C_0H^{\binom{k}{2}}$ is possible. Now $c_i=u+h_i$ are positive and each $\Delta=c_j-c_i$ divides $c_i$ and $c_j$. For $K=\operatorname{lcm}_i c_i$ we have

```math
K\le (2C_0H^{\binom{k}{2}})^k\le L^{1/10},\qquad
                 |\Delta/S-(x_j-x_i)|\le1/D .
```

Indeed $5\beta k\binom{k}{2}<1/40$.

Apply Maynard at $X=\lceil SU/K\rceil$ in length $X/D$, using the distinct forms $(K/c_i)n+1$. They are admissible since $n=0$ makes all forms one modulo every prime. The leading coefficients are at most $L^{1/10}\ll(\log X)^{12}$, their constant terms are one and $X^{2/3}\le X/D\le X$, since $\log X\sim L$. The positive lower bound in that theorem supplies an integer $n$ with at least two prime forms, say $p,q$ at labels $i<j$. Use

```math
z=(Kn+c_i)/\Delta,\qquad z+1=(Kn+c_j)/\Delta.
```

These are respectively multiples of $p,q$. For $d=x_j-x_i$, divide by $1\pm1/D$ in the difference estimate and use $SU\le Kn\le (SU+K)(1+1/D)$ and $c_j\le K=o(SU/D)$ to obtain (4). Taking $R=K$ works since $Kp,Kq>SU>eU$ and $\log(K^2K!)=o(L)$.

## Summing losses instead of insisting on a perfect hit

First take $U/D\le A\le U$. Iterate $y_0=A,\ y_{j+1}=F(y_j)$, stopping with $y_n>U$. There are $O(1+\log D)$ steps by (3). Set $b_j=1-\log(y_{j+1}/y_j)\in[0,1]$. For $40/D\le\eta\le1/4$, attach to each step with $b_j\ge\eta$ the distance interval

```math
[t_j,(1+\eta/4)t_j],\qquad t_j=(1+5/D)U/y_j .
```

Any distance from such an interval in (4) would give $z+1\le y_j$ and

```math
z/y_j\ge(1-2/D)/((1+5/D)(1+\eta/4))\ge e^{-\eta/2}.
```

For the last inequality the log loss is at most $9/D+\eta/4$. Since the arithmetic cap exceeds $eU$ and $z<y_j\le U$, (2) would give $F(y_j)>ez$, contradicting the size of $b_j$.

Put $s=\lceil\log_2 k\rceil$. There cannot be $s$ of these left ends in increasing order with successive ratios at least $2+8/\eta$. Starting with a point at zero, at each such $t$ append a copy of the old set translated by $t+a$, where $a$ is the old span. Inductively $a\le\eta t/8$, since $2+8/\eta=(1+\eta/4)/(\eta/8)$. The cross distances and new span are in $[t,(1+\eta/4)t]$. After $s$ doublings choose any $k$ points. All distances are in the forbidden union and in $[1,2D]$, contradicting (4).

Greedily taking the least remaining $t$ and removing through $(2+8/\eta)t$ covers the bad left ends by at most $s-1$ such clusters. Successive values from the iteration, read in reverse, have ratio at least $1+10^{-5}$. Consequently

```math
\#\{j:b_j\ge\eta\}\ll_k 1+\log(1/\eta).
```

Integrate in $\eta$ from 0 to 1. The part below $40/D$ costs $O((1+\log D)/D)$, the middle range has bounded integral and above $1/4$ use the count at $1/4$. Hence $\sum_j b_j=O(1)$. Since $y_n< eU$,

```math
n=\log(y_n/A)+\sum b_j \le W+O(1).
```

For the full range in (1), divide into a bounded number of consecutive integer ranges, each with log width at most $(\beta/2)\ell$. For each upper endpoint $V$ we have $\log\log V\ge\ell/2$ for large $U$. Each range is covered by its local argument, and the log widths sum to at most $W$. This proves (1).

**The obstruction to applying this result lower down is precise.** Step (3) pays for the worst isolated locations. Discarding it would leave no bound on how long the iteration waits at a single gap, regardless of the integral estimate. [The complementary window result](Spacing.md) works at a much lower explicit scale on a separate prime input and keeps its exceptional positions visible.

## All larger ratios, with many specified misses

The leading term persists for **arbitrarily wide ranges**. More strongly, the same relative error works when we insist on many different pairs for each list and protect against failures of prime tests.

Define $\tau_m(A,U)$ as before, requiring at least $m$ **distinct specified positions** missed by each list, inside its span. Define $\kappa_m(A,U)$ by asking for at least $m$ intervals (2) through every integer, with **all positions disjoint as two-site sets and all prime labels distinct throughout the entire collection**. This extra condition is convenient for the defect bound. Write $W=\log(U/A),\,\ell=\log\log U$.

**Extension.** For any fixed $0<\delta<1$ there is $A_0(\delta)$ such that for $U\ge A\ge A_0(\delta)$ and all integers $1\le m\le A^{1-\delta}$,

```math
m\{W-O(1+W/\ell)\}\ \le\ \tau_m\ \le\ \kappa_m\
     \le\ m\{W+O(1+W/\ell)\}.                                  \tag{5}
```

The implied constants can depend on the fixed inputs, never on $A,U,m$. On any range with $W\to\infty$ the ratio to $mW$ tends to one. On the ranges in (1) the additive error is $O_C(m)$. For the selected positions and any **one** subset of any span of full mass at least one with a cap in $[A,U]$, its number of missed specified pairs inside the span plus its number of failed prime tests is at least $m$. The prime test uses the least common multiple at that cap. For every served pair in a covering bundle, a distinct selected site forces failure of its prime test.

Here is the proof. In the iteration replace one certificate at a time by a collection of
$h(y)=\lceil y^{1-\delta/2}\rceil$ disjoint certificates with distinct prime labels, all through $y$. Maximize the **minimum** of their right endpoints, and put $F(y)$ one beyond that minimum. A collection is needed for (3), so we use an additional input here.

* Apply [DCYYSOFT, Theorem One](https://github.com/DCYYSOFT/sparse-egyptian-fractions/blob/0964ee1cf75efcac0d87a03d198fbb22aceb18ad/erdos-287/large-denominator-gaps/LargeGaps/Reduction.lean#L8-L12), [consecutive_large_factors](https://github.com/DCYYSOFT/sparse-egyptian-fractions/blob/0964ee1cf75efcac0d87a03d198fbb22aceb18ad/erdos-287/large-denominator-gaps/LargeGaps/Conclusion.lean), at $c=2.69$, $N=\lfloor y/2.69\rfloor$, $\epsilon=\delta/4$. At least $N^{1-\epsilon}$ different $z$ satisfy $N\le z<z+1\le y$ with both prime factors at least $N/C_0$, for some fixed $C_0$. Choose an integer $R>4C_0$. For large $y$, $R\,R!<N/C_0$, $R N/C_0>4N$ and $eN>1.001y$. Thus each certificate covers through $\lfloor1.001y\rfloor$. Any such prime occurs in at most $2y C_0/N=O(1)$ positions. A greedy selection loses a bounded factor for conflicts of sites or primes, leaving more than $h(y)$. This proves (3) with room. The use of a fixed factor here is related to [Sloan's day 27 count](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#L125-L139).
* In (4) Maynard actually gives $\gg X/(D(\log X)^k)$ integers. For one **common label pair** there are at least this many divided by $\binom k2$. Both prime labels and both consecutive sites strictly increase with the integer for this fixed pair. Each prime or site occurs at most twice. Discarding conflicts therefore loses at most a fixed factor. Since $K\le L^{1/10}$ and $D=L^\beta$, this leaves at least $U/(\log U)^{k+2}$ disjoint certificates satisfying (4) for the **same distance**, for sufficiently large $U$. This exceeds $h(y)$ for $y\le U$ in the iteration. The proof bounding losses now uses the minimum of their endpoints, with exactly the same inequalities.
* To keep only $m$ certificates per step globally, take the actual greedy steps in increasing order, including across the ranges below. Earlier choices exclude at most $4m$ members of the new collection per earlier step, by disjointness inside it. By (3) there are at most $O(1+\log(y/A))$ earlier steps. The ratio

```math
\frac{m(1+\log(y/A))}{h(y)}
 \le A^{-\delta/2}(1+\log(y/A))(y/A)^{-1+\delta/2}
```

is uniformly small for large $A$. Thus $m$ mutually disjoint fresh witnesses are always available. This pruning never reduces the guaranteed endpoint of a step.

For the range estimate use one greedy iteration without restarting it. Up to $Y=\lceil\exp\sqrt{\log U}\rceil$ there are $O(\sqrt{\log U})$ starting points by (3), and this expense is needed only if $A<Y$, when $W\gg\log U$. Partition the remaining **starting points** by log intervals of length at most $(\beta/2)\ell$ with upper ends $V$, cutting the last interval short. Since $\log\log V\ge\ell/2$, each part is inside $[V/(\log V)^\beta,V]$. The proof of the loss bound applies to each part, using $V$ in (4). The definition of $F$ depends only on $y$. Even a step crossing the end of its part is counted just once. Thus total loss is $O(1+W/\ell)$. Telescope as before and pay $m$ positions per step.

For the lower bound start Croot's construction at $\max(A,Y)$, using the common factor $e+O(\ell/\sqrt{\log U})$. We lose at most $O(1+W/\ell)$ intervals including the discarded initial range. Each disjoint list span demands $m$ positions of its own. This proves (5).

**Optional strengthening with a further paper input.** Use [Sloan's unsigned fourth-moment estimate](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#L140-L176) at 2.69. It replaces the first count by $\gg N/(\log N)^E$ for a fixed $E$. Then (5) holds up to $m\le A/(\log A)^H$ for a fixed $H>\max(E,k+2)+2$, by using $h(y)=\lceil y/(\log y)^{H-1}\rceil$. Indeed the last pruning ratio is now at most $(1+\log(y/A))^H (A/y)/\log A$. No estimate on the size of $H$ or the onset is needed. The signed improvement in the same report is not used.

The point of (5) is the **minimum size of a single collection fixed for all maxima**, including the simultaneous disjointness and the matching lower bound using actual lists. A large count for each maximum separately does not settle that optimization. Neither (1) nor (5) determines the minimum total number of misses in a single list of a given maximum.
