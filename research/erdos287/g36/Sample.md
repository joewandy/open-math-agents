# Eight groups and the prime distribution budget

Fix an integer $M$ with $\log\log\log M\ge65$. Write $B=\log M$, $k=2^{39}$, $K=k/8=2^{36}$. All logarithms are natural. The aim is a prime hit in each of two distinct groups **at the same integer**. This file gives the arithmetic sample and the progression estimate for [the scores](Scores.md). Compare [G33 Placement](../g33/Placement.md), [G32 Distribution](../g32/Distribution.md) and [the external sources and versions](../g32/Inputs.md). The construction below repeats [G34](../g34/Sample.md) with the new sizes. Its period may exceed powers of the logarithm even though the individual divisors are sufficiently small.

## 1. Reserve one prime before constructing the forms

Let $Y_0=\exp(B^{.4})$. The [Thorner–Zaman bounds, Lemma 2.3, Corollary 2.5 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4#page=4) allow at most one exceptional zero for the primitive characters of conductor at most $Y_0$ in

```math
|\Im s|\le Y_0,\qquad \Re s\ge1-1/(20\log Y_0).
```

Indeed $2\cdot9.645908801<20$. Its character is primitive quadratic, and $1-\beta\ge100/(\sqrt{r}\log^2r)$ for its conductor $r>400000$. Hence $r>B^{.7}$, since $B^{.05}>10(\log B)^2$. The odd part of $r$ is squarefree and its 2-part divides 8, as explained in G32. If all its prime factors were at most $2k$, we would have $\log r\le\log 8+2k\log(2k)<.7\log B$. Reserve one factor $p_*>2k$ if necessary. This prime will divide neither the fixed nor the moving moduli of any prime test. When there is no exception take all restrictions on $p_*$ as empty. The proof is existential.

## 2. A common progression

Use

```math
S_0=k^{900k},\quad S=10^6 k S_0,\quad H_0=10006S,\qquad Z=k^5.
```

For $i=1,\ldots,k$, put $i-1=g_iK+j_i$, $0\le j_i<K$, and choose

```math
g_iS+j_iS_0\le h_i\le g_iS+j_iS_0+S_0/100 .
```

We give details of the construction because the reserved prime must be avoided before the shifts are fixed.

For each prime $p\le2k$, write $i-1=(p-1)b_{ip}+r_{ip}$, $0\le r_{ip}<p-1$. Require

```math
h_i\equiv(1+r_{ip})p^{b_{ip}}\pmod {p^{\lceil k/(p-1)\rceil}} .
```

These valuations are exact. Every difference has the lesser of the two valuations, including equality, since at a common valuation the digits are different. The logarithm of the common modulus is less than $8k\log k$. Indeed use $1/(p-1)\le2/p$, $\sum_{p\le 2k}(\log p)/p\le2\log(2k)$ by the factorial, and bound the rounding part by $2k\log(2k)$. There are at least $k^{891k}$ candidates in each interval.

At each prime in $2k<p\le Z$ and also at $p_*$ if larger, require all residues distinct. Conditional on already fixed admissible positions, exclude their $r_p\le k-1$ residues. The [Rosser–Schoenfeld upper bound](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) $\pi(x)<2x/\log x$, by partial summation, gives $\sum r_p/p<10k$ including that extra prime. Thus $v=\prod(1-r_p/p)>e^{-20k}$. On a progression containing $H\ge k^{891k}$ candidates, the count with an optional prescribed residue at one other unreserved prime $P>Z$, or $P=1$ without it, is within

```math
2^{-60k}H/P+k^{420k}
```

of $vH/P$. Use the two Bonferroni truncations at $60k-1,60k$, since $(10k)^{60k}/(60k)!<2^{-60k}$. At most $(2+k^6)^{60k}$ progressions need rounding, irrespective of the size of the extra prime. This permits sequential construction.

Sample uniformly over all tuples satisfying these conditions. Given all other positions, the probability of any one residue at such a $P$ is at most $2/P+k^{-460k}$, by division by the estimate for $P=1$. For two distinct unordered edges take a vertex unique to the first edge. Condition on the others, then bound the second edge under the original law. Thus the probability that some prime above $Z$ divides two differences is at most

```math
(k^4/8)(8/Z+2H_0 k^{-920k})<1,
```

using $\log H_0<901k\log k$. Fix a good tuple. The reserved prime divides no difference.

For each large edge prime $p>Z$, let $e_p$ be its unique edge and $r_p$ its exponent on the difference. Set

```math
D=\prod_{p\le2k}p^k\prod_{p>Z\ \mathrm{on\ an\ edge}}p^{r_p+1},\qquad
 d_i=\prod_{p\le2k}p^{b_{ip}}\prod_{e_p\ni i}p^{r_p}.
```

By the Chinese remainder theorem choose $1\le u\le D$, zero at the small powers $p^k$. At a large edge prime require $u\equiv-h_i\equiv-h_j\bmod p^{r_p}$, avoiding the two negatives at the next power. No third position has that residue modulo $p$. Therefore

```math
\gcd(D,u+h_i)=d_i,\quad T_i(n)=A_i n+(u+h_i)/d_i,\quad A_i=D/d_i.
```

All primes of $D$ divide every slope and no intercept. For $j>i$, $\Delta=h_j-h_i=\gcd(d_i,d_j)$. The determinant $D\Delta/(d_i d_j)$ has no prime factor outside $D$. Thus at every prime outside $D$ all roots are simple and distinct.

Let $W$ be the squarefree product of all primes dividing $D$ and all primes through $Z$, omitting the reserved prime. Restore that prime **only** to the forbidden divisor support, called $W'$, so $W'=Wp_*$ or $W'=W$. Choose a single residue $n_0\bmod W$ avoiding all the roots, possible since primes of $W$ outside $D$ exceed $2k$. Put

```math
X=SM/D,\quad V=\log X,\quad w=\varphi(W)/W,\quad N_0=.01 X/W .
```

Sample $n\equiv n_0\bmod W,\ .98 X<n\le .99X$. In label $i$ the progression is reduced of modulus $\mathfrak{q}_i=A_iW$, with $\varphi(\mathfrak{q}_i)=A_i\varphi(W)$.

## 3. Check both sizes separately

The period can be much larger than the divisors coming off the individual labels. By [the prime lower bound](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6), $\log D\ge k\pi(2k)\log 2>\log H_0$. Counting all edges for $D$, and only incident edges for $d_i$, gives

```math
\begin{split}
 \log D&\le2k^2\log(2k)+k(k-1)\log H_0<1000 k^3\log k<e^{92},\\
 \log d_i&\le 8k\log k+(k-1)\log H_0<901 k^2\log k<.45 e^{65}.
\end{split}
```

Here $27<\log k<27.04$. See the rational checks. In particular

```math
.99B<V<B,\quad \log V\ge e^{65}-1,\quad
 \log(DW)\le2\log D+Z\log Z<e^{142}<V^{.001}.
```

The two endpoints in the $T_i$ coordinate are between $X$ and $2DX$, since $A_i\ge2$ and the intercept is less than $2D$. Also $u+h_i<.0001 SM$. Every prime hit $p=T_i(n)$ exceeds $\sqrt M$, and $M/p<2d_i/S<V^{.51}$. Consequently with $m=\lfloor M/p\rfloor$, $m!\,m<p$ by $(V^{.51}+1)\log(V^{.51})<V/2$. This last test is applied to the **individual** divisor, even though $D$ itself need not be below a power of $V$.

## 4. Weighted progression estimate

Take the following adaptation of [G32](../g32/Distribution.md), with the reserve just fixed. Write $F=A_i W$ and

```math
E(m,x)=\max_{(a,m)=1}
 \left|\sum_{\substack{\ell\le x\\ \ell\ {\rm prime}\\ \ell\equiv a\bmod m}}\log\ell
                    -x/\varphi(m)\right|.
```

For $X\le x\le 2DX$ and each $i$, we need

```math
(1+V)^{3k}\sum_{\substack{q\le X^{.499985}\\q\ {\rm squarefree},\ (q,W')=1}}
 (4k)^{\omega(q)} E(Fq,x)\le x\exp(-.2 V^{.1}).                 \tag{D}
```

Here $\omega$ counts distinct primes. In this proof only put $R_0=\exp(V^{.1})$. In particular $10^5<W\le DW<\exp(V^{.001})<R_0$, while $R_0^2<Y_0$.

For any integer modulus $10^5\le b\le R_0^2$ avoiding the omitted prime and any reduced class, the following uniform estimate holds with the von Mangoldt weight $\Lambda$:

```math
\frac{\varphi(b)}x\left|\psi(x;b,a)-\frac{x}{\varphi(b)}\right|
 \le Y_0^{-1/5}.                                                \tag{1}
```

Here $\psi(x;b,a)$ includes prime powers. To see this, use [Bennett, Martin, O'Bryant and Rechnitzer v3, Proposition 6.2](https://arxiv.org/pdf/1802.00085v3#page=62) with smoothing order 4, height $Y_0$, $\delta=Y_0^{-1/4}<(x-2)/(4x)$. Their [equations (2.2)–(2.6)](https://arxiv.org/pdf/1802.00085v3#page=12) use only zeros in the open critical strip. At fixed $b$, each primitive character of conductor dividing $b$ induces just one character, with the same strip zeros. For $T\ge Y_0$, [Thorner and Zaman, Lemma 2.8](https://arxiv.org/pdf/2208.11123v4#page=5) bounds the count over all conductors through $T$ and heights through $T$ by $.64T^3\log T$. We use $b\le R_0^2<Y_0$.

* Above height $Y_0$ the smoothing coefficient is at most $16(1+4\delta)^5\delta^{-4}\le100Y_0$. On dyadic blocks $2^jY_0<|\gamma|\le2^{j+1}Y_0$ use the count just stated and the denominator $|\gamma|^5$. The total is at most $10^4\log(Y_0)/Y_0$.
* Through $Y_0$, reflection in the critical line also gives $|\beta+i\gamma|\ge1/(20\log Y_0)$. Since $V>.99B$ and $\log Y_0=B^{.4}$, we have $V/(20\log Y_0)>V^{.6}/21$. The sum, including the factor $1+2\delta$, costs at most $50Y_0^3(\log Y_0)^2\exp(-V^{.6}/21)$.
* Add $2\delta$ and the explicit term $(\varphi(b)/x)(\log b\log x/\log2+.2516b\log b)$. The latter is less than $X^{-1/2}$. The four bounds sum to less than $Y_0^{-1/5}$. For example $V^{.6}/21>10\log Y_0$ and $Y_0^{.05}>10^8(\log Y_0)^2$.

For any primitive $\chi$ of conductor $r\le R_0$ avoiding the omission, apply (1) at $b=Wr$. This belongs to the stated range, has no omitted prime and is a multiple of $r$. Multiply each reduced progression by its character value and sum. Restore any missing prime powers at primes dividing $b$, at cost $\omega(b)\log x\le10V^2$. With $\delta_\chi=1$ just for the primitive principal character, this gives

```math
\left|\psi(x,\chi)-\delta_\chi x\right|\le xY_0^{-1/6}.          \tag{2}
```

This treatment includes the principal term and does not require an unspecified threshold in a prime number theorem.

### All conductors together

Set $Q=X^{.49999}$. Sum first over **all** moduli $m\le Q$ avoiding the possible omitted prime. Orthogonality and induction from primitive characters bound the error for each progression with the von Mangoldt weight by

```math
10V^2+\frac1{\varphi(m)}
 \sum_{r\mid m}\ \sum_{\chi\bmod r}^{*}
                |\psi(x,\chi)-\delta_\chi x| .
```

As before, the additive term pays for prime powers lost on inducing. The total coefficient on each conductor $r$ is at most

```math
\sum_{s\le Q/r}\frac1{\varphi(rs)}
 \le \frac{10V}{\varphi(r)} .
```

Indeed $\varphi(rs)\ge\varphi(r)\varphi(s)$ and $\sum_{s\le Q}1/\varphi(s)\le (1+\log Q)\prod_p(1+1/(p(p-1)))\le e(1+\log Q)$, by expanding $s/\varphi(s)$ over squarefree divisors. The small-conductor total is thus at most $10VR_0xY_0^{-1/6}$.

For $U<r\le 2U,\ R_0\le U<Q$, use [Akbary and Hambrook, Theorem 1.2](https://www.cs.uleth.ca/~akbary/EBVT-Final.pdf#page=2) with parameter $2U$. The sum of $r/\varphi(r)$ times the absolute primitive sums is at most

```math
49\left(4x+8\sqrt x\,U^2+6\cdot2^{3/2}x^{2/3}U^{3/2}
                       +10x^{5/6}U\right)(\log x)^{7/2}.
```

There is no primitive principal character here. Multiply by $10V/U$ to insert the conductor coefficient. There are at most $2V$ dyadic blocks and $V\le\log x\le2V$. Their sum is bounded by

```math
10^7 V^6 x\left(R_0^{-1}+ X^{-.00001}+X^{-.08}+X^{-1/6}\right)
```

since $U\le Q$. Passing from $\Lambda$ to the prime weight costs at most $10 Q\sqrt x\,V^2$, by summing integer bases for powers of exponent at least two. Including $10QV^2$ for induction errors gives

```math
\sum_{m\le Q,\ p_*\nmid m} E(m,x) \le x\exp(-.8 V^{.1}).         \tag{3}
```

The subscript involving $p_*$ is dropped when absent. For the last comparison $30\log V<V^{.1}/10$, $V^{.4}/6>4V^{.1}$ and $.00001V>4V^{.1}$ are more than sufficient.

### Reinstating the expansion coefficients

We have $Fq\le \exp(V^{.001})X^{.499985}\le Q$, with distinct moduli for distinct $q$ at fixed $F$. The trivial estimate $E(m,x)\le10xV/m$ uses at most $x/m+1$ terms and $m/\varphi(m)\le e(1+\log m)$ by the same divisor expansion. Apply Cauchy–Schwarz with (3). The left side of (D) is bounded by

```math
x (1+V)^{3k}\exp(-.4V^{.1})
 \left(10V\prod_{p\le X}(1+16k^2/p)\right)^{1/2}.
```

For $p\le X$, $1/p\le e/p^{1+1/V}$, so $\sum_{p\le X}1/p\le e\log\zeta(1+1/V)\le3\log(1+V)$. The log of the prefactor apart from $x$ and the exponential is below $40k^2\log(1+V)<.2V^{.1}$, since $\log k<28,\ \log V\ge e^{65}-1$. This proves (D). Only the cited classical, explicit estimates were used here. They are external mathematical inputs. The Lean proofs here start at the resulting score and geometry assumptions.
