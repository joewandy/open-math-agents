# An extra coordinate in the eleven-group argument

**Paper result for review.** Set

```math
k=11\cdot2^{11000},\qquad J=11004,\qquad
 B_{\rm sh}=2^{\,2^{\,10000J k^2}} .
```

Subject to the analytic estimates in [the shared-modulus argument](shared-distribution.md), the H4 conclusion holds for every $B\ge B_{\rm sh}$ and every eligible lower endpoint. The lower threshold has $\log\log\log B_{\rm sh}\approx15272.18$, compared with about $34681$ in [the original eleven-group argument](../triple/README.md). The lower endpoint of H4 has triple logarithm about 2.21. This still leaves the interval from that endpoint to $B_{\rm sh}$ open. The analytic steps include adaptations of [X. Peng, v1, §§5 and A–B](https://hexagonmath.org/pdf/2612.00039v1#page=10) and the cited zero-free input. They have not been established in Lean.

Three changes work together.

1. The second-moment lower bound uses an extra polynomial with **one** long coordinate. Every new prime sum still tests just one prime. Its moduli fit under the ordinary half-level. This gives an additional positive term about $.48T$ in the lower bound where the earlier argument used $T^2$.
2. [The switched count](switch.md) subtracts a lower estimate for a marked divisor. Over-subtraction on numbers with three such factors is paid for by interchanging which of the two labels supplies a prime or product. We adapt this to three-factor sieve weights.
3. In Type II retain the small auxiliary modulus and class in the first Cauchy inequality. Thus both columns of the square have the same auxiliary class. The forced equality of the short residues modulo that modulus has to be included in the comparison. The [distribution calculation](shared-distribution.md) obtains exponents .568 and .0132, allowing enough support for the original polynomial.

## Geometry and estimates

Use [the eleven-group construction](../triple/README.md#geometry) with the new $k,J,B_{\rm sh}$. With $S,D,c_i,u,h_i,T_i$ as there, $X=SB/D,\ V=\log X$, it gives $V>2^{9000Jk^2}$, $D<k^{1000k^3}$, $C_*=\max c_i<k^{1000k^2}$ and $C_*^2 C_*!<B$. The inequalities use $\log_2 k<J$ and $k>2^{11000}$. Use the same interval $2.997X<n\le2.999X$ and class $n_0\bmod W$ avoiding all roots of the forms, with

```math
Z=2^{k^{3/2}},\quad W=\prod_{p\le Z}p,\quad
 w=\varphi(W)/W,\qquad N=.002 X/W.
```

For a prime test at label $i$, the endpoints are $x_\pm=A_i c_\pm X+b_i$, $c_-=2.997,\ c_+=2.999$, and the fixed class is $A_i n_0+b_i\bmod F$, $F=A_i W$. We have $\log F\le\log D+Z\log Z<2^{k^{1.6}}$, and every prime of $F$ is below $x_\pm^{.14}$.

Keep [the centered polynomial](../local/count.md#a-finite-polynomial) $P$ and the notation $I,J_1,T,M_d$ with

```math
h=.0065 V/(k\log k),\quad Y=10^{-13}V,\quad \delta=.0066,\quad
 T=\frac{k J_1^2}{wVI},\qquad M_d=I^{k-d}J_1^{2d}.
```

Let $C_g$ count prime labels in group $g$ and $C=\sum_g C_g$. Denote $\sum_n f(n)/(NM_0)$ by $[f]$. This bracket does not include the polynomial. Put $\epsilon=10^{-5}$, $\lambda=.48$. We will show $T>49$, and

```math
\begin{split}
 [P^2]&\le1+\epsilon,\qquad [P^2C]\ge(1-\epsilon)T,\\
 [P^2\textstyle\sum_g C_g^2]&\le(1+\epsilon)T+3.474 T^2/11,     \tag{1}\\
 [P Q]&\le\epsilon T,\qquad [Q^2]\le(\lambda+\epsilon)T+\epsilon T^2,\\
 [P Q C]&\ge(\lambda-\epsilon)T-\epsilon T^2 .                  \tag{2}
 \end{split}
```

Here $Q$ is the extra polynomial defined below. The significance of (2) follows by expanding

```math
0\le[(PC-TP-Q)^2] .
```

Equations (1)–(2) give

```math
[P^2 C^2]\ge(1-8\epsilon)T^2+(\lambda-3\epsilon)T .
```

If no two occupied groups have distance 3 through 8 then at most three groups are occupied, so $C^2\le3\sum_g C_g^2$ pointwise. This contradicts (1) since

```math
(1-8\epsilon)-3\cdot3.474/11-(3-\lambda+6\epsilon)/49>.001.
```

Thus the selected pair gives the two consecutive multiples in $(B/e,B]$. The [factorial exclusion](../local/geometry.md#the-common-interval-and-the-exclusion) rules out both independently. In detail each multiplier is at most $C_*$, and each prime exceeds $B/C_*> C_* C_*!$ and has square above $B$. A nonempty row cleared by $C_*!$ would give a positive sum of at most $C_*$ terms, each at most $C_*!$, divisible by that prime. The harmonic sum requirement places the smaller multiple in the span. This is the required conflict.

## The original polynomial and the pair estimate

We have $7625<\log k<7630$, $k^4/(wh)<10^{-20}$, $h/Y<10^{-20}$ and $\log k-17<\log(1+Y/h)<\log k$. The [harmonic integrals and concentration estimates](../local/count.md#size-and-concentration) imply

```math
|I/(wh)-1|<10^{-10},\quad wh(\log k-18)<J_1<wh(\log k+1),
 \qquad T>\frac{.0065(7625-18)^2}{(1+10^{-10})7630}>49.
```

The ordinary logarithms have sum of means below $.006501V$ and variance below $1.01khY$. After allowing $4Y$ for marked factors, the upper tail at $\delta V$ is bounded by $1.01khY/(.000098V)^2<10^{-11}$. All model estimates for $P^2$ carry over. Its mass and one-prime moments have the same errors as in [the direct count](../local/count.md#counting-the-mass-and-single-primes), replacing the crude $X^{.98}$ remainder by $X^{.99}$ since $2\delta+31/32<.99$. In particular the upper estimate $[P^2C]\le(1+\epsilon)T$ also holds.

For the pair moment apply [the switched argument](switch.md#the-correction-for-three-divisors) with

```math
a=.152,\qquad c=.233,\qquad b_0=.56799 .
```

The prime mark, triple correction, signed sieve product and local probabilities are defined there. The only change to the shape of the weights is to the upper long factor in the **error term** of (4) there. At a marked prime $p$ replace that formula by

```math
U_s L_l-(U_s-L_s)U_l',
```

where $L_l$ still uses endpoint $X^a$ and level $X^{b_0}/p$, but $U_l'$ uses endpoint $X^{.05}$ and level $X^{b_0-.05}/p$. This smaller endpoint gives an upper bound on the exact no-hit condition at $X^a$, so the product inequality still holds. The reduced level allows all the cubic tests from slot three of the combined tuple onwards. All choices of weights now meet the support conditions of [the distribution estimate](shared-distribution.md#claim-and-support).

The [sieve expectation calculation](switch.md#estimating-the-expectations) applies with the same $.00005$ allowances. In detail $3<b_0/a<4,\ 2.20<(b_0-t)/a<2.74$ for $a\le t<c$, $2<4b_0<3$, and the new error factor has level ratio above five. For this last factor $F(s)\le2$ by the delay equations on successive unit intervals from two onwards. Its local no-hit product divided by that at $X^a$ is below 3.05 by the Mertens bounds. Thus the short-gap error in the marked subtraction divided by $\mathcal E\Pi_s\Pi_l g_p$ there is at most $1.1\cdot10^{-6}\cdot3.05(2+1.1\cdot10^{-8})<7\cdot10^{-6}$. After summing with the factor $1/2$ and using (5) there this costs less than .000025. The remaining local errors in that subtraction total less than .00001. All these estimates use the [explicit linear sieve of Bordignon, Johnston and Starichkova, Proposition 13](https://arxiv.org/pdf/2207.09452v6#page=14).

In [the enlarged triple count](switch.md#counting-the-switched-products), still use 1024 cells. The residual exponent lies strictly between $c$ and $4a$ since $1-3c>c,\ 1+10^{-9}-3a<4a$. The distinguished prime lies in $[x^{.14},x^{.24}]$. All factors are above $x^{.14}$, and the shorter sampling interval here still gives $x_+/(x_+-x_-)<5000$. The same transfer errors hold by the two shared-modulus estimates for the prime and the product with one short prime variable. In particular the auxiliary moduli are at most $X^{2\delta}=X^{.0132}$, and the coefficient and Fourier losses in [the transfer](switch.md#transfer-to-the-actual-classes) still fit (D1). The higher powers in the triple correction cost less than $X^{.9}$.

Using the integrals $H,J_0$ and the finite upper sum $H_3$ of the switched argument, the rational certificate gives

```math
H\le3.838162213,\quad J_0\ge .437703708,\quad H_3\le .040407153,
 \qquad H-J_0+H_3/b_0+.001<3.472600.
```

Consequently $[P^2 X_i X_j]\le 3.474(T/k)^2$ for prime indicators $X_i,X_j$ at distinct labels. There are fewer than $k^2/11$ ordered distinct pairs inside groups, proving (1).

## A second polynomial

For a row $\boldsymbol m=(m_i)$ write $U_{\boldsymbol m}(n)$ for the product over its prime assignments of $1/p-1_{p\mid T_i(n)}$, with each prime used at most once in a row. Define

```math
\begin{split}
 L&=\sum_{\substack{m\le X^\lambda\\(m,W)=1}}1/m,\qquad
 \kappa=J_1/(wV),\\
 Q_l(n)&=\sum_{\rm rows}
  1_{e^Y<m_l\le X^\lambda}\,
  1_{\prod_{i\ne l}m_i\le X^\delta}
          \left(\prod_{i\ne l}y(m_i)\right) U_{\boldsymbol m}(n),
       \qquad Q=\kappa\sum_{l=1}^k Q_l.
 \end{split}
```

Here $y(m)=1_{\log m\le Y}/(1+\log(m)/h)$ as in $P$. Every assigned prime is above $Z$. The cutoff at $e^Y$ concerns the entire integer in the long coordinate $l$. It does not exclude small prime factors of that integer. This distinction is needed to obtain $L/(wV)=\lambda+O(10^{-12})$, with absolute error below $10^{-12}$ by the harmonic bound $|L-w\lambda V|\le k^4$.

### Model calculation

Use the [independent local matrices](../local/count.md#the-independent-residue-model) through $X^\lambda$. For a prime test on $i$, replace all hits on label $i$ by zero in each polynomial and use the model avoiding that root. In a reference pairing all ordinary assignments must occur on both sides at the same coordinate. A matched ordinary assignment contributes $1/p$ once, and a marked assignment contributes $1/p$ for each side on which it occurs.

For upper estimates after deleting primes, drop the lower cutoff $e^Y<m_l$ in each long coordinate. These enlarged row coefficients are decreasing under deletion of any prime, so [the matrix expansion](../local/count.md#the-independent-residue-model) bounds the difference between expectation and reference by $10^{-9}$ times its enlarged untruncated comparison. Indeed at each exceptional prime there are at most $(k+1)^2$ entry errors of absolute value at most $10/p^2$. The product of $1+10(k+1)^2/p^2$, less one, is at most $10^{-9}$ on the whole extended range. Deletion introduces no new ordinary mismatches and enlarging coefficients on the resulting rows suffices even if deletion makes a previously long integer too small.

The following table gives each comparison **before** dividing by $I^k$, multiplying by $\kappa$, and accounting for the density $1/(wV)$ at a tested prime.

| Product | Tested label | Enlarged comparison | Original reference |
|---|---|---:|---|
| $P Q_l$ | none | $J_1 I^{k-1}$ | zero |
| $Q_l^2$ | none | $L I^{k-1}$ | at most the comparison |
| $Q_lQ_r,\ l\ne r$ | none | $J_1^2 I^{k-2}$ | zero |
| $P Q_i$ | $i$ | $J_1 L I^{k-1}$ | at least $1-10^{-8}$ times the comparison |
| $P Q_l,\ l\ne i$ | $i$ | $J_1^3 I^{k-2}$ | zero |

For the zero entries, an ordinary coordinate would have to match an integer $>e^Y$ to one $\le e^Y$. In the fourth row the long coordinate is marked, so no such equality is needed. To get the lower bound there, draw $k-1$ ordinary integers with law $y^2/(mI)$, one with law $y/(mJ_1)$, and a final independent integer up to $X^\lambda$ with law $1/(mL)$, all prime to $W$. The first $k$ together exceed $X^\delta$ with probability below $10^{-11}$ by the same variance estimate as for $P^2$. The last is $\le e^Y$ with probability at most $(wY+k^4)/L<3\cdot10^{-13}$. The entire product has a repeated prime with probability at most $(k+2)^2\sum_{m>Z}m^{-2}<10^{-12}$ by monotonicity of the three weights. Every remaining sample is an allowed reference term after normalization. Dropping all restrictions for the enlarged comparisons explains the entries, including the two factors $J_1$ at the marked coordinate of the last row.

In particular the accumulated bounds after normalization are small even for the off-diagonal rows. The first row's enlarged sum is $k\kappa J_1/I=T$. For the second and fourth it is $T L/(wV)$, using the additional $1/(wV)$ for the fourth. The third and fifth have enlarged sums at most $T^2$. Thus after summation the matrix errors and the one reference lower-bound loss are below $10^{-7}(T+T^2)$, with the first row alone costing below $10^{-8}T$.

### Transferring the new moments

In either the ordinary or marked polynomial the absolute coefficient bound of [the original expansion (3)](../local/count.md#counting-the-mass-and-single-primes) applies to a fixed pair of rows' **types**, meaning a fixed pair among $P,Q_l,Q_r$ after summing their allowed integer assignments. Indeed the coefficient of one specified set of hits at a squarefree $q$ is bounded by $3^{\omega(q)}(1+V)^{2k}$. Each hit is selected by the left row, right row or both, and unselected assignments have the reciprocal weights giving the harmonic bound. The sum of absolute coefficients over all tests is at most

```math
X^{r_1+r_2}(1+V)^{4k},\qquad
 r_j=\begin{cases}
      \delta&\text{for a row of }P,\\
      \lambda+\delta&\text{for a row of }Q_l .
     \end{cases}
```

This follows by bounding the number of expansions per row by $\prod_i\tau(m_i)$ and inserting $X^{r_j}/\prod_i m_i$ as in the direct proof. All tested roots outside $W$ are distinct.

Thus the mass calculations use only progression rounding, with $r_1+r_2\le2\lambda+2\delta=.9732$. Including the $k^2$ summations leaves total rounding below $X^{.98}$. In a mixed prime test for $P Q_l$, the modulus satisfies

```math
q\le X^{\lambda+2\delta}=X^{.4932},\qquad Fq\le x^{.494}
```

at each endpoint. Apply the small-modulus mean bound on [Peng pp. 11–12](https://hexagonmath.org/pdf/2612.00039v1#page=11) to $Fq$ with $d=.001$, taking the maximum over reduced classes. The auxiliary labels now choose from $k-1$ ordinary roots, so their count and the coefficient $3^{\omega(q)}$ together at each modulus cost at most $\tau(Fq)^{J+2}$. This is below $x^{10^{-26}}$ by (D2) in [the distribution argument](shared-distribution.md#splitting-into-three-factors). After both endpoints, the harmonic bounds, the $k^2$ summations and fixed factors, the total discrepancy is below $X^{.9995}$. Here $\kappa<1$, and (D1) applies to the harmonic and fixed factors. The higher powers of the tested prime can be removed with error below $X^{.995}$, since $.4932+.5<.995$ and the full absolute expansion bound is available. All these errors are below $10^{-9}N$.

The main term at each tested prime now has exactly the independent unit probabilities and factor $N/(wV)$ for the prime indicator weighted by $\log T_i/V$. To remove this last weight in the **signed** mixed moment, use $0<\log T_i/V-1\le\log(10D)/V<k^{-3}$ and the actual mass estimates. Indeed

```math
k^{-3}[|P Q| C]\le k^{-2}\sqrt{[P^2][Q^2]}<10^{-8}T
```

by Cauchy since $C\le k$. This proves (2) using the table. In particular the prime mean bound is only used for a product of $P$ and one long-coordinate polynomial. Its use on $Q^2$ with a further prime test would require substantially larger moduli.
