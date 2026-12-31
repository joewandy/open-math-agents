# Five groups and the prime distribution budget

Fix an integer $M$ with $\log\log\log M\ge300$. Write $B=\log M$, $k=5\cdot2^{205}$, $K=k/5$. All logarithms are natural. The aim is a prime hit in each of two distinct groups **at the same integer**. This file gives the arithmetic sample and the progression estimate for [the scores](Scores.md). Compare [G33 Placement](../g33/Placement.md), [G32 Distribution](../g32/Distribution.md) and [the external sources and versions](../g32/Inputs.md). The substantially larger period makes the old small-wheel argument inapplicable.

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

At each prime in $2k<p\le Z$ and also at $p_*$ if larger, require all residues distinct. Conditional on already fixed admissible positions, exclude their $r_p\le k-1$ residues. The [Rosser–Schoenfeld upper bound](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) $\pi(x)<2x/\log x$, by partial summation, gives $\sum r_p/p<10k$ including that extra prime. Thus $v=\prod(1-r_p/p)>e^{-20k}$. On a progression containing $H\ge k^{891k}$ candidates, the count with an optional prescribed residue at one other prime $P>Z$, or $P=1$ without it, is within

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
 \log D&\le2k^2\log(2k)+k(k-1)\log H_0<1000 k^3\log k<e^{444},\\
 \log d_i&\le 8k\log k+(k-1)\log H_0<901 k^2\log k<\tfrac12 e^{300}.
\end{split}
```

Here $143.70460<\log k<143.70461$. See the rational checks. In particular

```math
.99B<V<B,\quad \log V\ge e^{300}-1,\quad
 \log(DW)\le2\log D+Z\log Z<e^{730}<V^{.001}.
```

The two endpoints in the $T_i$ coordinate are between $X$ and $2DX$, since $A_i\ge2$ and the intercept is less than $2D$. Also $u+h_i<.0001 SM$. Every prime hit $p=T_i(n)$ exceeds $\sqrt M$, and $M/p<2d_i/S<V^{.51}$. Consequently with $m=\lfloor M/p\rfloor$, $m!\,m<p$ by $(V^{.51}+1)\log(V^{.51})<V/2$. This last test is applied to the **individual** divisor, even though $D$ itself need not be below a power of $V$.

## 4. Weighted progression estimate

For $X\le x\le2DX$ use the prime-weight discrepancy $E(m,x)$ in [G32 Distribution](../g32/Distribution.md). The needed bound is

```math
(1+V)^{3k}\!\!\!\sum_{\substack{q\le X^{.499985}\\q\ {\rm squarefree},\ (q,W')=1}}
       (4k)^{\omega(q)} E(\mathfrak{q}_iq,x)\le x\exp(-.2 V^{.1}).          \tag{D}
```

We record the precise changes in the earlier proof. Keep $R=\exp(V^{.1})$ and use the above $Y_0=\exp(B^{.4})$. For $10^5\le m\le R^2$ avoiding the reserved prime, the bound (1) there holds. Indeed the [Bennett–Martin–O'Bryant–Rechnitzer formula, Proposition 6.2](https://arxiv.org/pdf/1802.00085v3#page=62) with order 4, height $Y_0$, smoothing $Y_0^{-1/4}$, uses zeros of conductors dividing $m$. The omitted factor excludes the only possible exception, and reflection gives the same separation from 0. Use [Thorner–Zaman Lemma 2.8](https://arxiv.org/pdf/2208.11123v4#page=5) through height $Y_0$ and on the higher dyadic blocks exactly as in G32. The low-height cost is now at most $50Y_0^3\log^2(Y_0)\exp(-V^{.6}/21)$, since $V>.99B$. The high-height cost remains $10^4\log(Y_0)/Y_0$. Adding the smoothing and explicit errors gives $Y_0^{-1/5}$ for the discrepancy normalized by $\varphi(m)/x$. Apply this at $m=Wr$ for each conductor $r\le R$ avoiding the reserved prime, using $10^5<W<R$. This gives (2) there, $xY_0^{-1/6}$ for the character sum error.

Sum over all moduli through $Q=X^{.49999}$ avoiding the reserved prime. The conductor multiplier is at most $10V/\varphi(r)$. Small conductors cost $10VRxY_0^{-1/6}$. On $U<r\le2U,\ R\le U<Q$, the [Akbary–Hambrook estimate, Theorem 1.2](https://www.cs.uleth.ca/~akbary/EBVT-Final.pdf#page=2) with parameter $2U$ gives the same calculation as in G32 with $X^{-.00001}$ replacing $X^{-.003}$. The remaining exponents $-.08,-1/6$ are still valid since $X^{-1/3}Q^{1/2}\le X^{-1/12}$. The errors for primitive induction and prime powers are bounded by $10QV^2+10Q\sqrt{x}\,V^2$. Since $.00001V>4V^{.1}$, the sum of all $E$ is at most $x\exp(-.8V^{.1})$.

Finally $\mathfrak{q}_i q\le\exp(V^{.001}) X^{.499985}\le Q$. They are distinct at fixed $i$. Cauchy–Schwarz as in G32 with $E(m,x)\le10xV/m$ recovers (D), since $40k^2\log(1+V)<.2V^{.1}$. These arguments use explicit ordinary prime-distribution estimates below the square-root level. There is no use of a distribution hypothesis on pairs of primes.
