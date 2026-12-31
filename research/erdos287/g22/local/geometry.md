# Separate divisors for the affine forms

Fix

```math
k=26\cdot 2^{4\,000\,000},\qquad J=4\,000\,005,\qquad
 B\ge B_*:=2^{\,2^{\,10000J k^2}} .
```

All unmarked logarithms are natural. This note gives the arithmetic part of the proposed upper theorem. It refines the smaller template. The idea of arranging groups that force neighboring multiples is due to [Xuyang Peng, §2](https://hexagonmath.org/pdf/2612.00039v1#page=3).

The useful parameter is how much of each integer must be removed to expose a potential prime. The common period can be much larger. We use one Chinese remainder translation for all the points. We then remove a **different divisor at each point**. At a prime belonging to just one pair the two endpoints absorb that prime power. The other points pay nothing. The intercepts after division can vary.

## Positions

Use indices $i=1,\ldots,k$ in 26 consecutive groups. Write $i-1=g_i k/26+j_i$, $0\le j_i<k/26$. Set

```math
S_0=k^{900k},\qquad S=10^6 k S_0,\qquad
 U_0=26 S+S_0<k^{900k+7}.
```

We need $0<h_i\le U_0$ in the intervals

```math
[Sg_i+S_0j_i,\, Sg_i+S_0j_i+S_0/100].
```

Here and below an edge means any unordered pair of distinct indices. The following three properties suffice.

1. At each $p\le 2k$, all valuations $b_{ip}=v_p(h_i)$ are below $k$, and $v_p(h_j-h_i)=\min(b_{ip},b_{jp})$.
2. No $2k<p\le k^5$ divides any difference.
3. Each $p>k^5$ divides at most one difference.

For completeness choose the small prime classes by writing $i-1=(p-1)b+r$, $0\le r<p-1$, and prescribing $h_i=(r+1)p^b\bmod p^{\lceil k/(p-1)\rceil}$. This gives property 1, also when two valuations coincide. The product $C$ of the moduli has $\log C\le 6k\log(2k)<8k\log k$, since $\sum_{p\le m}\log p/p\le 2\log m$ by counting multiples in $m!$. The available progressions have at least $k^{891k}$ elements each. Zero is excluded by the prescribed classes.

Fix at most $k-1$ other coordinates. For every medium prime forbid their $a_p$ residue classes. The density $A_*=\prod(1-a_p/p)$ is at least $e^{-20k}$, since $\sum a_p/p<10k$ and $a_p<p/2$. For a progression of length $H_i$, count admissible values, optionally fixing one residue modulo a prime $P>k^5$. Use $P=1$ with no additional condition. The count differs from $A_* H_i/P$ by at most

```math
2^{-60k}H_i/P+k^{420k}.
```

Indeed truncate inclusion and exclusion at $60k-1$ and $60k$. The sum of the errors from the Chinese remainder theorem is at most $(1+k^6)^{60k}$, and the two density bounds differ by at most $(10k)^{60k}/(60k)!<2^{-60k}$. This permits a sequential choice avoiding all medium primes.

Now sample uniformly from all tuples satisfying the first two properties and these intervals. Conditional on every other coordinate, the chance of a specified residue modulo $P>k^5$ is at most $2/P+k^{-460k}$. For two distinct edges, condition on everything except a vertex of the first outside the second, apply the bound, then apply it to the second edge. The probability of a violation of property 3 is at most

```math
\frac{k^4}{8}\left(8/k^5+2U_0 k^{-920k}\right)<1 .
```

Fix such a tuple. For any edge there is a large prime on its difference. Indeed the difference exceeds $S_0/2$, while its small part divides $C$. This last fact will ensure strict inequalities for the roots.

## Translation and division

For each large prime occurring on a difference let $a_p$ be its exact valuation there, and $e_p$ its unique edge. Define

```math
D=\prod_{p\le 2k}p^k\prod_{p>k^5,\,e_p\text{ defined}}p^{a_p+1},
 \qquad
 c_i=\prod_{p\le2k}p^{b_{ip}}\prod_{e_p\ni i}p^{a_p}.
```

Choose $1\le u\le D$ by the Chinese remainder theorem. Prescribe zero modulo every small $p^k$. For $e_p=\{i,j\}$, first prescribe $-h_i\bmod p^{a_p}$, then choose a lift modulo $p^{a_p+1}$ avoiding both $-h_i$ and $-h_j$. They forbid at most two lifts. For every other vertex $l$, $p\nmid u+h_l$ by uniqueness of the edge. Thus

```math
A_i=D/c_i,\quad b_i=(u+h_i)/c_i,\quad
 T_i(n)=A_i n+b_i
```

are integral, every prime of $D$ divides every $A_i$, and $(b_i,D)=1$. For $i\ne j$ write $d_{ij}=|h_i-h_j|$. We have

```math
d_{ij}\mid c_i,\quad d_{ij}<c_i,\qquad
 A_i b_j-A_j b_i=D(h_j-h_i)/(c_i c_j).
```

The strict inequality follows from a large prime on a different edge at $i$. Every prime of the determinant divides $D$. In the coordinate $h=T_i(n)$ the condition that $T_l(n)$ vanish modulo a number prime to $D$ is

```math
h\equiv(h_i-h_l)/c_i .
```

These rational roots are nonzero, of absolute value below one, and distinct units modulo each prime outside $D$.

We have

```math
c_i\le C U_0^{k-1}<k^{1000k^2},\qquad
 D\le(2k)^{2k^2} U_0^{2\binom k2}<k^{1000k^3}.
```

Every prime of $D$ is below $U_0$. In the other direction $D>U_0$, by the small prime factors alone, for example by taking one prime per dyadic interval up to $k$ and using Bertrand's postulate. Thus $1\le b_i\le 2D$. Uniformly on the range under consideration, $D^2<B$, $S<D$, and for $X=SB/D,\ V=\log X$,

```math
\sqrt B<X<B,\quad V>2^{\,9000 J k^2},\qquad
  \max c_i<V^{1/8}.
```

These comparisons use $\log_2 k<J$ and $B\ge B_*$. In particular writing $C_*=\max c_i$, we have $C_*^2 C_*!<B$ by bounding the factorial by $C_*^{C_*}$.

## The common interval and the exclusion

Take $6.997X<n\le6.999X$. If prime values of the forms occur in at least eight groups, two occupied groups have index difference from 7 through 19. To see this rotate the indices modulo 26 to put an occupied group at zero. Without such a difference all occupied groups lift to $[-6,6]$, where a span of at least 7 would itself give such a difference.

For the selected $i<j$, writing $d=h_j-h_i$, we have $6.9999 S\le d\le19.0001 S$. Both

```math
z=\frac{Dn+u+h_i}{d}=\frac{c_i}{d}T_i(n),\qquad
 z+1=\frac{Dn+u+h_j}{d}=\frac{c_j}{d}T_j(n)
```

are integers. They lie in $(B/e,B]$ since $6.997e>19.0001$ and $6.999SB+2D<6.9999SB$. Both primes exceed $B/C_*$, directly from the formula for $T_i$. For either prime $p$ we have $p^2>B$ and $p>C_* C_*!$. In every span in H4, use the common clearing denominator $\operatorname{lcm}(2,\ldots,B)$. Its $p$-part is exactly $p$. Cancel its remaining part modulo $p$, then multiply by $C_*!$. A nonempty selected row gives a positive sum of terms $C_*!/m$, with $1\le m<C_*$, that is divisible by $p$ and smaller than $p$. This is impossible. Finally if $A>z$ the available harmonic sum is at most $\log(B/z)<1$. Thus $z,z+1$ witness H4 with the two primes, even when the two rows make independent choices.

The construction and existence argument are on paper. A separate finite test below the stated scale only exercises the translation and the identities. The remaining task is the simultaneous prime estimate in the other notes here.
