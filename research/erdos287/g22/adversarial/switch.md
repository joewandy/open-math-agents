# A switched estimate for two primes

**Scope.** This is a proposed paper proof of the H4 conclusion for

```math
B\ge 2^{2^{10000J k^2}},\qquad k=26\cdot 2^{800000},\qquad J=800005.
```

It uses [the 26-group construction](../local/geometry.md), [the centered square](../local/count.md) and the two estimates in [the distribution argument](switch-distribution.md). The analytic dependencies include [X. Peng, v1](https://hexagonmath.org/pdf/2612.00039v1), [Bordignon, Johnston and Starichkova, v6](https://arxiv.org/pdf/2207.09452v6), and the [Rosser–Schoenfeld Mertens bounds](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). The finite checks below do not verify these analytic steps. The [three-factor approach](../triple/distribution.md) has a better proposed range. This alternative uses only two factors in the distribution argument and leaves most of H4, including its entire lower end, open.

The change is to subtract a lower estimate for one medium prime divisor at the second label. Subtraction can overcount composites with three or more such factors. For this correction we interchange the two labels. A product having three prime divisors has an available short prime variable for the distribution estimate. Only the first two ordered divisors have to be the smallest, so isolating the second on a grid suffices.

## Scales and moments

Use the local construction at the displayed $k,J$. Its inequalities still hold since $k>2^{800000}$, $\log_2 k<J$, and $B$ has the stated lower bound. In particular, with its $X=SB/D$, $V=\log X>2^{9000J k^2}$, all endpoints $x_\pm=A_i c_\pm X+b_i$, $c_-=6.997,\ c_+=6.999$, satisfy $X<x_\pm<10DX$. We have $1<\log x_\pm/V<1+10^{-9}$, and $x_+/(x_+-x_-)<5000$. We keep the forms $T_i(n)=A_i n+b_i$, class $n_0\bmod W$, and notation $N=.002X/W,\ w=\varphi(W)/W,\ Z=2^{k^{3/2}}$.

Use exactly [the polynomial $P$, marked polynomial $P_E$, $I,J_1,T,M_d$ and reference pairings](../local/count.md#a-finite-polynomial), with

```math
Y=10^{-13}V,\qquad \delta=.00112,\qquad
  h=\frac{.00110V}{k\log k}.
```

The size, reference pairing and one-prime arguments there give

```math
\begin{split}
 T&>609,\qquad \sum_n P(n)^2\le (1+\epsilon)N M_0,\qquad \epsilon=10^{-5},\\
 (1-\epsilon)T/k &\le
 \frac{\sum_n P(n)^2 1_{T_i(n)\ {\rm prime}}}{N M_0}
 \le(1+\epsilon)T/k.
\end{split}                                                        \tag{1}
```

Here are the changed numerical checks. We have $554400<\log k<554600$, $\log k-10<\log(1+Y/h)<\log k$, $k^4/(wh)<10^{-20}$ and $h/Y<10^{-20}$. Hence $T>.00110(\log k-11)^2/((1+10^{-10})\log k)>609$. The mean of the ordinary logarithms in the reference pairing is below $.001101V$, their variance below $1.01khY$, and $4Y$ covers the marked terms. The upper tail is at most $1.01khY/(.000018V)^2<10^{-11}$. The rounding and single-prime errors remain below $X^{.98}$, since $2\delta+31/32<.972$. In particular, the [two-marked independent expectation (2)](../local/count.md#the-independent-residue-model) remains within $10^{-8}M_2$ of $M_2$.

For any two distinct labels $i,j$ we claim

```math
\sum_n P(n)^2 1_{T_i(n),T_j(n)\ {\rm prime}}
 \le 3.670\,N M_0(T/k)^2,\qquad
 N M_0(T/k)^2=\frac{N M_2}{w^2V^2}=:\mathcal M.                 \tag{2}
```

For the rest of the argument take $E=\{i,j\}$.

## The correction for three divisors

Put

```math
a=.144,\qquad c=.226,\qquad b_0=.53799,\qquad
 \mathcal P=\{p\text{ prime}:X^a\le p<X^c\}.
```

For a positive integer $z$, let $P^-(z)$ be its smallest prime factor with $P^-(1)=\infty$, $R(z)=1_{P^-(z)\ge X^a}$, and $n(z)$ the number of **distinct** divisors of $z$ in $\mathcal P$. Define

```math
C_3(z)=\sum_{\substack{p,q,r\in\mathcal P,\ p\le q\le r\\ pqr\mid z}}
             1_{P^-(z/(pqr))\ge q}.
```

For $z>X$ we have

```math
1_{z\ {\rm prime}}\le R(z)\left(1-\tfrac12 n(z)\right)+\tfrac12 C_3(z).
                                                               \tag{3}
```

At a prime this is equality. At a composite with $R=1$ and at least three distinct eligible divisors, order the eligible prime factors with multiplicity and use the first two as $p,q$. Each distinct remaining value $r$ gives a triple and there are at least $n(z)-2$ choices. Ties among the factors are allowed. The other cases follow from nonnegativity. The list lemma verifies the count for any length.

In (3) take $z=T_j(n)$ and multiply by $P_E(n)^2\Lambda(T_i(n))/V$. At two prime values $P_E=P$ and $\Lambda(T_i)\ge V$. Elsewhere the combined right side is nonnegative. For the signed part we count with $\Lambda(T_i)/V$. For the $C_3$ part use $1+10^{-9}$ times an upper sieve for primality of $T_i$, with a separate error for higher prime powers. This error in the sum is below $X^{.9}$. Indeed there are at most $100\sqrt{10DX}(1+V)^2$ relevant powers, $C_3(z)\le\tau(z)^3$, and [the expansion (3)](../local/count.md#counting-the-mass-and-single-primes) bounds $P_E^2$ absolutely by $X^{2\delta}(1+V)^{4k}$. Use (D2) for the divisor factor.

## Direct and reversed sieves

Use the independent residue model with the distinguished label a unit. In the direct sieve this label is $i$, and in the reversed sieve it is $j$. At $p>Z$ the other marked label has hit probability $g_p=1/(p-1)$. Put $y_0=X^{10^{-12}},\ D_s=X^{.000004},\ D_b=X^{b_0}$. All polynomial primes are below $y_0$. We use upper and lower Rosser sums. A squarefree tuple of decreasing primes $r_1>\cdots>r_l$ contributes coefficient $(-1)^l$ provided

```math
r_1\cdots r_{d-1}r_d^3<D'
```

at each odd $d$ for an upper sum and each even $d$ for a lower sum. Here $D'$ is the level. Include the empty tuple. The sum over tuples of hits is respectively above or below the indicator of no hits. Group discarded subsets by their first failed prefix. For each such prefix, the signed sum of discarded subsets is zero if a smaller hit remains and is the sign of the prefix otherwise.

Use $U_s,L_s$ at level $D_s$ on $Z<p<y_0$. Write $U_l,L_l$ for the sums on $y_0\le p<X^a$ at the following levels. For $R$ alone use $U_s U_l$ at long level $D_b$. For the subtracted term with marked divisor $p\in\mathcal P$ use the lower bound

```math
U_s L_l-(U_s-L_s)U_l
                                                               \tag{4}
```

at long level $D_b/p$, multiplied by the hit at $p$. Indeed for exact indicators $A,B$ the difference $AB-(4)$ is
$U_s(B-L_l)+(U_s-A)(U_l-B)+(A-L_s)U_l\ge0$.
For the reversed sieve use $U_s U_l$ with long range $y_0\le p<X^{.25}$ and level $D_b$.

### Estimating the expectations

For a range of primes with local probabilities $g$ write $\Pi=\prod(1-g_p)$. Use [Bordignon, Johnston and Starichkova, Proposition 13](https://arxiv.org/pdf/2207.09452v6#page=14) and [Table 1, (7)–(8)](https://arxiv.org/pdf/2207.09452v6#page=5). These apply to the stated prefix tests by their first-failure expansion (28)–(30). At $s=\log D'/\log z\ge2$ with sieve endpoint $z$, the independent upper and lower expectations, divided by $\Pi$, are bounded respectively above by $F(s)+1.1\cdot10^{-8}$ and below by $f(s)-1.1\cdot10^{-8}$. Indeed take dimension parameter $10^{-10}$, for which the two constants are at most 106 and 107 by monotonicity, and $e^2 h(s)\le1$ in their notation. This applies both to $g_p$ on the long range and to
$g'_p=1/(p-k+1)$ on the short range. For the dimension condition, on an interval $[u,v)$ starting above $Z$ the reciprocal product is at most

```math
\frac{\log v}{\log u}\left(1+\frac{10}{\log^2 u}+\frac{20k}u\right).
```

Use [Rosser–Schoenfeld, Theorem 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) and sum $4k/p^2$ for the change from $1/p$. Starting before the range only enlarges the allowed logarithmic ratio. The same estimates give

```math
\prod_{Z<p<X^\eta}(1-g_p)=(1+e_\eta)\frac{e^{-\gamma}}{w\eta V},
 \qquad |e_\eta|<10^{-9},\qquad \eta=a,\ .25,                    \tag{5}
```

including any endpoint prime. Here $\gamma$ is Euler's constant.

For the short range let $A$ denote the no-hit indicator, put $\Pi_s=\prod_{Z<p<y_0}(1-g_p)$, and let $\mathcal E={\bf E}_E P_E^2$ be the independent expectation when both marked labels are avoided. Exactly
${\bf E}[P_E^2 A]=\mathcal E\Pi_s$.
By [the change of probabilities (4)](../local/count.md#two-labels-without-discarding-the-overlaps), applied to the nonnegative $U_s-L_s$,

```math
0\le {\bf E}[P_E^2(U_s-A)]
 \le {\bf E}[P_E^2(U_s-L_s)]\le 1.1\cdot10^{-6}\mathcal E\Pi_s.
                                                               \tag{6}
```

Indeed the normalizing factors cancel the change of $\Pi_s$, so the upper bound after division by $\mathcal E\Pi_s$ is $F(s)-f(s)+2.2\cdot10^{-8}$ with $s=4\cdot10^6$. For $s\ge1$, the difference is $2e^\gamma\rho(s-1)/s$, where $\rho=1$ on $[0,1]$ and $u\rho'(u)=-\rho(u-1)$ for $u>1$, by (8) of the cited paper. The identity $u\rho(u)=\int_{u-1}^u\rho(t)\,dt$ for $u>1$ precludes a first zero and gives $\rho\le1$. Also $e^\gamma<2$ from $\gamma\le\sum_{d=1}^6 1/d-\log6$. This proves (6). The long-range sums and any extra hit at $p$ are independent of all these short-range quantities.

The direct unmarked upper term after division by $M_2/(wV)$ is at most $H+.00005$, where

```math
H=\frac{2}{b_0}\left(1+\int_2^{b_0/a-1}\frac{\log(u-1)}{u}\,du\right).
```

In fact $3<b_0/a<4$, so integrate the delay equation $(sF(s))'=f(s-1)$ with $f(v)=2e^\gamma\log(v-1)/v$ on $[2,3]$. Equations (5) and (6) and $|\mathcal E/M_2-1|<10^{-8}$ give the stated allowance. The reversed upper expectation, in the same units, is at most $2/b_0+.00005$ since $2<4b_0<3$.

For each marked subtraction put $t=\log p/V$, $s=(b_0-t)/a$. We have $2.16<s<2.74$, $f(s)>.1$, $F(s)<2$. The expectation of (4) with its hit, weighted by $P_E^2$, is at least

```math
\mathcal E \Pi_s \Pi_l g_p\left(f(s)-3\cdot10^{-6}\right),
```

where $\Pi_l=\prod_{y_0\le p<X^a}(1-g_p)$. Indeed the expectation of $L_l$ is positive, so in the positive term use just the exact short no-hit expectation as a lower bound. The gap term is controlled by (6). By (5), summing and multiplying by $1/2$ gives a lower bound $J_0-.00005$ in units $M_2/(wV)$, where

```math
J_0=\int_a^c\frac{\log((b_0-t)/a-1)}{(b_0-t)t}\,dt .
```

For this replacement, uniformly over subintervals $[u,v)\subseteq[a,c]$, $\sum_{X^u\le p<X^v}g_p$ differs from $\log(v/u)$ by at most $10^{-14}$ by the Mertens bounds and $\sum_{m\ge X^a} 2/m^2$. Partial summation costs at most 100 times this error, as the test function $\log((b_0-t)/a-1)/(b_0-t)$ and its derivative have absolute value below 100. Also $\sum_{\mathcal P}g_p<1$, so the error from the $3\cdot10^{-6}$ term is below $2\cdot10^{-5}$.

## Counting the switched products

In this section the distinguished coordinate is $T_j$. Its endpoints are $x_\pm=A_j c_\pm X+b_j$, and put $\mathcal L=x_+-x_-$. Divide $[a,c)$ into 1024 equal intervals $[u,v)$. For the triple with $\log q/V\in[u,v)$, enlarge the summation to all

```math
X^a\le p<X^v,\qquad X^u\le q<X^v,\qquad X^u\le r<X^c,\qquad
 P^-(m)\ge X^u,\qquad x_-<pqrm\le x_+ ,                         \tag{7}
```

where $p,q,r$ are prime. This enlargement applies to the nonnegative upper sieve on $T_i$. It is permissible for the enlarged sum to count extra orderings. The first prime $p$ is now free of all constraints on $q,r,m$ apart from the product interval. This will be important for the progression estimate.

Define the finite quantity

```math
H_3=\sum_{[u,v)}
 \max\left(\frac{.568}u,\frac1{1-2v-c}\right)
       \log(v/a)\log(v/u)\log(c/u).
```

The total unrestricted count in (7), summed over intervals, is at most

```math
(H_3+10^{-7})\mathcal L/V.                       \tag{8}
```

We give details to justify the uniform constant for the residual integers $m$.

Fix $p,q,r$ in (7) and write $Y_\pm=x_\pm/(pqr)$. Throughout the residual interval the exponent $\log y/V$ is between $1-2v-c$ and $1+10^{-9}-3a$. The lower limit is at least $1-3c>c$. The upper limit is below $4a$. Thus a residual integer in question is a product of one, two or three primes, all at least $z=X^u$.

Apart from a cost below $2Y_+/X^a$ for repeated primes, its count is the sum over $l=1,2,3$ of $1/l!$ times the number of ordered prime tuples of length $l$ with product in $(Y_-,Y_+]$ and all factors at least $z$. For the repetition bound sum $Y_+/d^2$ over integers $d\ge X^a$. In these ordered integrals replace the prime measures by $dt/\log t$, one factor at a time. Holding the other variables fixed with product $P$, the remaining interval has upper endpoint $Y_+/P\ge X^a$ whenever nonempty. The discrepancy is at most

```math
10^{12}(1+V)^2 X^{-a/32}Y_+/P
```

by [Peng (6)](https://hexagonmath.org/pdf/2612.00039v1#page=9) with modulus one, removal of higher powers and partial summation. Endpoint terms fit this bound too. The reciprocal mass of each remaining variable is bounded by $2V$ for either measure. Since $Y_+/(Y_+-Y_-)<5000$, all these errors together are below $10^{-14}(Y_+-Y_-)/V$.

The density for the resulting continuous integral at $y$ equals

```math
\frac{\omega(\log y/\log z)}{\log z}.
```

Here $\omega(s)=1/s$ for $1\le s\le2$ and $s\omega(s)=1+\int_1^{s-1}\omega(t)\,dt$ for $s\ge2$. Indeed the one-factor density is $1/\log y$. For more factors choose the smallest factor $w$, so the remaining product has cutoff $w$. Equality of continuous factors has measure zero. The choice cancels a factor $l$ in $l!$. Hence the additional density is

```math
\int_z^{\sqrt y}\omega(\log y/\log w-1)\frac{dw}{w\log^2 w}
      =\frac1{\log y}\int_1^{\log y/\log z-1}\omega(t)\,dt
```

when the range exists. This proves the recursion by induction over unit intervals. All possible lengths are included here by the upper bound $y<z^4$.

We have $\omega(s)\le\max(1/s,.568)$. On $[2,3]$ use $(1+\log(s-1))/s$ and the tangent bound for $\log$ at $1/.568$, with $\log(1/.568)<.568$. Above three use $(s\omega(s))'=\omega(s-1)\le .568$ successively. Consequently the residual count is at most

```math
\frac{\mathcal L}{pqr V}
 \left(\max\left(\frac{.568}u,\frac1{1-2v-c}\right)+10^{-14}\right).
```

For the three remaining reciprocal prime sums use the same Mertens replacement as for $J_0$, now with $1/p$ in place of $g_p$. Their logarithms are below one, and the displayed maximum is below five. The accumulated errors of the 1024 intervals fit (8).

## Transfer to the actual classes

The sum (7) is of the second kind in [the distribution argument](switch-distribution.md#a-product-with-one-prime-variable) with $x=x_+$, $y=x_-$. Indeed the coefficient at $d=qrm$ is bounded by $\tau(d)^2$, as the two chosen divisors $q,r$ determine $m$. Its prime factors are at least $X^a>x^{.14}$. The prime $p$ lies in $[x^{.143},x^{.227}]$ and $F=A_j W$ has all prime factors below $x^{.14}$. Use that product estimate in each of the 1024 intervals. For the direct terms use the prime estimate at $x_\pm$ in the $T_i$ coordinate.

We justify factorization of the sieve coefficient for these applications. In particular the sum over the extra prime in $\mathcal P$ in the direct subtraction is **inside one coefficient**. Bounding a separate distribution error for each such prime would lose the estimate.

1. The short factor is one upper or lower Rosser weight after expanding (4). Its coefficients have absolute value at most one and are supported on squarefree integers at most $D_s$. For the lower weight this size assertion at its first free slot follows from $y_0<D_s$, and thereafter from the preceding tested prefix at every free slot.
2. For the long tuples, including the extra prime as first slot if present, every slot satisfies the bound

```math
r_1\cdots r_{i-1}r_i^2<D_b.             \tag{9}
```

For a tested slot this follows from the cubic cutoff, and for a slot following a test it follows by decreasing order. With an initial marked prime $p$ and lower long weight, the first two tests in (9) use $2c<b_0$ and $c+2a<b_0$. These bounds also cover a lone mark. All cubic tests on the rest are precisely prefix tests containing $p$, since the long level is $D_b/p$.
3. For any split of $x^{.538}$, reserve $D_s$ in its larger capacity. The remaining capacities have product at least $X^{.537996}$. The two-bin argument of [the direct proof](../local/count.md#transferring-the-pair-bound) now applies by (9), allowing $2^{10^{18}+2}<X^{.000006}$ for dyadic enlargement. There are fewer than $10^{18}$ slots as every long prime is at least $X^{10^{-12}}$. The ordering and prefix tests use at most two finite Fourier interval tests per slot, with the marked slot merely constrained to its stated interval. Thus each of the finitely many direct and reversed sieve terms separately has factorization bound [Peng (7)](https://hexagonmath.org/pdf/2612.00039v1#page=10) after division by $\mathcal A=(100V)^{4\cdot10^{18}}$, including the short factor. This expansion is independent of the polynomial tests.

In either coordinate the [ordinary-root expansion (3)](../local/count.md#counting-the-mass-and-single-primes) involves an auxiliary squarefree modulus $q'\le X^{2\delta}\le x^{.00224}$, and the weighted sum at each choice of its ordinary roots has coefficient bounded by $\tau(q')^2(1+V)^{2k}$. For the sieve modulus $t$, overlap with $q'$ gives zero before transfer because the required roots are distinct. In the independent unit model it also gives zero. Otherwise the joint probability is $1/\varphi(q't)$. The fixed class in coordinate $l=i$ or $j$ is $A_l n_0+b_l\bmod A_l W$, with $\varphi(A_l W)=A_l\varphi(W)$. The [root hypotheses and height bounds](../local/geometry.md#translation-and-division) are the same in either direction.

By the two estimates in [the distribution argument](switch-distribution.md), the error in all transfers combined, even before division by $V$ in the direct terms, is below

```math
10^7 VDX\,\mathcal A(1+V)^{2k}e^{-V^{1/100}/4}
     <10^{-9}\mathcal M .
```

Indeed there are at most $2V$ auxiliary dyadic intervals per application. The size bound follows by (D1), with $V>2^{9000J k^2}$, $\log F<2^{k^{1.6}}$, $W\le F$, $D\le k^{1000k^3}$ and $M_2\ge1$. For the direct terms the main factor before the independent expectation is $N/(wV)$ including the von Mangoldt normalization. For the reversed terms it is bounded by $(H_3+10^{-7})N/(wV)$ by (8), before the factor $(1+10^{-9})/2$. This latter count uses the unrestricted product total divided by $\varphi(A_j W)$.

Hence, after including the power error, the pair constant in (2) is bounded by

```math
(H+.00005)-(J_0-.00005)
 +\frac{1+10^{-9}}2(H_3+10^{-7})(2/b_0+.00005)+10^{-7}
 < H-J_0+H_3/b_0+.001 .
```

## Numerical certificate and exclusion

The [exact rational checks](switch_check.py) give

```math
H\le4.051639198368624,\qquad
 J_0\ge.474246339208759,\qquad
 H_3\le.048790141350284,\qquad
 H-J_0+H_3/b_0+.001\le3.669082539916541<3.670 .
```

For the first two integrals use 4096 equal intervals. Bound the numerator of the positive integral from above at the right and its denominator from below at the left. In the subtraction bound the numerator from below at the right, with a denominator bound $(b_0-u)v$ on $[u,v]$. All logarithms have arguments in $[1,2]$. For $z=(t-1)/(t+1)$ use 17 terms of $2\sum_{i\ge0} z^{2i+1}/(2i+1)$ for $\log t$. Bound the remaining positive tail by $2z^{35}/(35(1-z^2))$. The code rounds outwards to multiples of $10^{-15}$. The finite grid for $H_3$ is already an upper bound, with no limiting approximation left to take. This gives (2).

If there are never eight occupied groups, the [two Cauchy inequalities](../local/count.md#why-eight-groups-must-be-occupied) from (1) and (2) would imply

```math
(26/7)(1-\epsilon)^2
 \le(1+\epsilon)\big(26(1+\epsilon)/609+3.670\big).
```

The left side exceeds the right side by more than .00148. Hence there are eight occupied groups. The [arithmetic exclusion](../local/geometry.md#the-common-interval-and-the-exclusion) now gives the H4 conclusion in the stated range.
