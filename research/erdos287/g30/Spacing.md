# A spacing theorem with explicit exceptions

An exact list uses distinct denominators greater than one and has reciprocal sum one. The question is how many adjacent **positions** we can choose in advance, before seeing the maximum or the list. The baseline below uses a stated preprint result. The [sharper count](Count.md) needs more of its proof. The [cost theorem in the same windows](Windows.md) needs the shorter interval verified there. The [unrestricted asymptotic theorem](Cost.md) has a different proof.

## A common choice on almost all cells

Fix a real $U$ and put

```math
L=\log U,\quad \ell=\log L\ge10^{14},\quad D=L^{1/20000000},\quad
 W=\log D\ge5\,000\,000,\quad r=2.715566,\quad n=\lceil W/\log r\rceil .
```

Divide $[U/D,U]$ into $n$ cells $[Y_i,rY_i]$, clipped at $U/D$, with $Y_i=U/r^i,\ i=1,\ldots,n$. Boundary points may belong to two cells. Here $0.999<\log r<1$ and $1.001 r<e$.

**Result on paper.** At most five blocks of at most nine consecutive cells each need be set aside. In every other cell there is a **fixed** set of at least

```math
Q_0=\lceil\ell/19530\rceil
```

disjoint two-site pairs $z,z+1$ in $[Y_i/1.001,Y_i]$, each site divisible by its own prime. All these primes within a cell are distinct. In particular $Q_0$ exceeds five billion even at the starting scale. All the following statements use the very same pairs in that cell.

* Every exact list with maximum in the cell misses all these pairs inside its span.
* For **any** integers $2\le A\le M$ with $M$ in the cell and $\sum_{j=A}^M1/j\ge1$, take one arbitrary subset $S\subseteq[A,M]$. Count how many of these pairs it misses. Add the number of distinct primes $p\le M$ for which $p\nmid\sum_{j\in S}C_M/j$, where $C_M=\operatorname{lcm}(2,\ldots,M)$. The result is at least $Q_0$. No endpoint selection or equality for $S$ is required here.
* If one wants the primes and sites different throughout the window, one can keep **500** pairs per remaining cell. Different cells have disjoint placement intervals because $r>1.001$. A previously used prime rules out at most one pair in each fresh collection and $1000n<Q_0$.

The exceptional cells have combined log length at most $45\log r<45$. At least one uninterrupted run of good cells has log length greater than $(W-45)/6\ge833325$. This is an existence statement. It does not locate the exceptional blocks. It gives neither a solution for every maximum nor an immediate count by ordinary length. The distinct count on ordinary integers is given [below](#counting-maxima-as-integers).

## One selection throughout

At each site $v$ require a prime $p\mid v$ and an integer $k$ with

```math
U<p(k+1),\qquad k\,k!<p.                                      \tag{1}
```

For every cap $M$ in the cell, $z+1\le M$ and $M\le1.001rz<ez$. If $A>z$, even the entire harmonic interval has mass at most $\log(M/z)<1$. So both sites are internal to the interval in the sense $A\le z<z+1\le M$.

For a selected site $v$ the corresponding prime test must fail. In fact $p\le M<p^2$, and clearing by $k!$ after cancelling the unit $C_M/p$ gives a positive sum at most $k\,k!<p$. A pair that is hit thus uses at least one failed prime, which can be charged to no other pair. With exact mass the cleared sum equals $C_M$ and no test fails. This proves the conclusions on one word. Counts are of missed adjacent positions. One long gap in a list may contribute several.

[The placement proof in Lean](G30Spacing.lean) keeps a whole set of pairs together. [G30Word](G30Word.lean) checks span, charging and exact selection. [G30Rows](G30Rows.lean) checks the stronger conclusion with the actual failed congruences, including the least common multiple. The theorems atMost45 and atMost45Rows bound the number of bad cells given the supply below. The block decomposition and analytic supply are written arguments.

## The geometric input and the five blocks

Here is the precise supply needed. For every finite set of at least 63 real points with every positive distance in $[1,64D]$, there is **one distance** $d$ in that set and a family of $Q$ pairs with distinct prime labels satisfying (1) and

```math
.9999 U\le dz,\qquad d(z+1)\le1.0003U              \tag{2}
```

simultaneously for the family. Take $Q=Q_0$ here or the larger value in [Count](Count.md).

If a cell lacks the required family, its whole distance interval

```math
[t_i,1.0005t_i],\qquad t_i=1.0003r^i
```

is forbidden as an output of (2), since $1.0005\cdot1.0003<.9999\cdot1.001$. All intervals are inside $[1,64D]$ since $r^n\le rD$.

Suppose six bad indices could be chosen in increasing order, successive indices at least nine apart. Their successive scales increase by at least $r^9>4002$. Start with the single point 0. At each scale $t$, translate the entire previous set of span $a$ by $t+a$ and adjoin the copy. Inductively $a\le1.0005t/4002=.00025t$. All cross distances and the new span lie in $[t,1.0005t]$. Now all positive distances of a 64-point set are forbidden, a contradiction. Repeatedly take the least remaining bad index and remove that index and the next eight. This takes at most five blocks. The [earlier G22 packing](../g22/windows/README.md) used wider intervals appropriate to individual maxima. The important change here is the narrow placement needed for a **single collection good throughout a cell**.

## Supplying many pairs using just a prime existence result

We use [Wankang Chen, Proposition 4.7, aiXiv 2612.03514v2](https://aixiv.online/html/2612.03514v2). See [G22's review](../g22/windows/sieve.md) and [explicit placement](../g22/windows/supply.md). We give the multiplicity argument in detail because the proposition returns only one parameter with two prime forms.

Use any 63 points, translated so $0=x_0<\cdots<x_{62}\le64D$. Put $S=L^{1/6000000}$ and $H=65DS$. By §§1–3 of the placement proof there are $h_i\in[Sx_i,Sx_i+10^{-6}S]$ such that one can use the same residue class $u=u_0\bmod P$ for all the divisibilities

```math
h_j-h_i\mid u+h_i,\qquad i<j .
```

Here $P$ is the small-prime modulus $C$ times the product of the prime powers above the cutoff $2^{21}$ on the differences, one prime assigned to only one edge. Use $0<u_0\le P$. Every difference divides $P$, including its small-prime part by the prescribed valuations. Thus $h_{62}-h_0\le P$, $h_0\le10^{-6}S<P$, and $h_i\le2P$. The bounds from G22 give $P\le CH^{1953}$ and $63\log(2P)<.027\ell$.

Make $J=\lceil\ell/10\rceil$ choices. For $0\le j<J$, let

```math
b_j=10^6(1.0002)^j,\quad u=u_0+\lceil b_j\rceil P,\quad
 c_i=u+h_i,\quad K=\operatorname{lcm}_i c_i,\quad X=SU/K,\quad V=\log X .
```

For each choice, $b_jP\le c_i\le(b_j+4)P$, and

```math
\log K<.027\ell+63(\log 10^6+.0002j)<.029\ell .
```

In particular $L/2<V<2L$ and $\log V>\ell-1$. For $H_0=\prod_{p\le10^{12}}p$, $W_0=\operatorname{lcm}(\operatorname{rad}K,H_0)$, $N_0=8(\operatorname{rad}K)H_0$, the logarithm of $\max(8K,KW_0,W_0^2,N_0)$ is at most $2\log K+4\cdot10^{12}+\log 8<.099\ell<.1\log V$. Here $\operatorname{rad}K$ is the product of its distinct prime divisors. This verifies Chen's (4.5).

For each $j$ the proposition gives $X<n\le1.0001 X$ and two labels $i<i'$ for which $(K/c_i)n+1$ and $(K/c_{i'})n+1$ are prime. With $\Delta=h_{i'}-h_i$, take

```math
z=(Kn+c_i)/\Delta,\quad z+1=(Kn+c_{i'})/\Delta,\quad d=x_{i'}-x_i .
```

The sites are integer multiples of their primes and (2) follows from $|\Delta/S-d|\le10^{-6}$ and $1/X<10^{-6}$. For either prime $p$ we have $Kp>SU>U$ and $K^2K!<U$ since $4K\log(2K)<e^{.029\ell}\ell<L/2$. Hence (1) holds with $k=K$. Each prime exceeds $U/K>\sqrt{2U}$, so the two-site pairs cannot overlap if their primes differ.

Primes from distinct translates cannot coincide. For translate $j$ the primes lie between

```math
\frac{SU}{(b_j+4)P}\quad\text{and}\quad
     \frac{1.000101\,SU}{b_j P}.
```

The upper end for $j+1$ is below the lower end for $j$ since $1.000101(1+4\cdot10^{-6})<1.0002$. There are only 1,953 unordered label pairs. One pair occurs at least $\lceil J/1953\rceil\ge Q_0$ times, giving the same $d$ on those translates. This proves the supply. We do not choose the successful labels in advance.

## Counting maxima as integers

The following count concerns individual maxima, allowing different placements at every maximum. For every $M\in[U/D,U]$ set $t_M=1.001U/M$ and $J_M=[t_M,2.71t_M]$. A distance in $J_M$ in (2) gives a family inside every eligible span since $2.71\cdot1.001<.9999e$. Thus for the maxima lacking such a family, the union of the $J_M$ cannot contain all positive distances of a 63-point set. The [G22 component proof, §§3–4](../g22/windows/README.md#4-control-whole-intervals-of-failures) now applies verbatim to that union. At most eight intervals with product of endpoint ratios below $62/2.71$ cover these failures. The remaining integers number at least $(2.71/62)U-U/D-9>.0437U$. This argument does not infer an ordinary count from the 45-cell result.

With the separate [G28 attainability estimate](../g28/Reach.md), more than **$0.0436U$** of the original integers also have a list starting at least at $M/3$. Indeed cover the window from above by intervals $[X,2X)$ with successive $X=\lceil(U+1)/2^j\rceil$, beginning at $j=1$ and ending at the first $X\le U/D$. Their sum is at most $1.01U$ and $X>U/(2D)$. In G28's first bound $\log X>L/2$ and $1+\log H_+<3\ell$, so the total loss is below $.0001U$. For every one of those attainable maxima the conclusion about misses still holds for **every** exact list. This uses a separate witness for existence, never as a replacement for a list under test.

G22 already excluded a single simultaneous cover on this many integer scales. [Sloan's count](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#L125-L176) has a stronger quantifier on maxima asymptotically and no numerical onset there. Our claims here concern multiplicity at an explicit scale, actual failures on one word, and the cost of choosing positions before knowing the maximum. Neither the upper end of this window nor its lower end is near the 6,611-digit continuous endpoint at the start of G30.
