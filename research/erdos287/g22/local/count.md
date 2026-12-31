# From the distribution estimate to many occupied groups

Use [the affine forms, scales and groups](geometry.md), in particular $X=SB/D,\ V=\log X$, and assume [estimate (D)](distribution.md) and the individual progression estimate [Peng (6)](https://hexagonmath.org/pdf/2612.00039v1#page=9). We prove that for some $6.997X<n\le6.999X$ at least eight groups have a prime value.

## A finite polynomial

Put $Z=2^{k^{3/2}}$, $W=\prod_{p\le Z}p,\ w=\varphi(W)/W$. We have $Z>U_0$. At every prime of $D$ the intercepts are units and the slopes vanish. Every other prime of $W$ exceeds $2k$, so at least one class avoids the at most $k$ roots. Fix such an $n_0\bmod W$ by the Chinese remainder theorem. All sums on $n$ use this class and the indicated interval. Write $N=.002X/W$.

Use the centered polynomial of G21 with different parameters. Set

```math
\delta=.00046,\quad h=\frac{.00042V}{k\log k},\qquad
 Y=10^{-13} V,\qquad
 y(m)=\frac{1_{\log m\le Y}}{1+\log(m)/h}.
```

A row assigns each used prime $p>Z$ to one label $i$. Write $m_i$ for its product of primes and take

```math
b(\mathbf m)=1_{\prod m_i\le X^\delta}\prod_i y(m_i),\qquad
 P(n)=\sum_{\rm rows} b(\mathbf m)
       \prod_i\prod_{p\mid m_i}\left(\frac1p-1_{p\mid T_i(n)}\right).
```

We may restrict to $p\le e^Y$. A row uses no prime twice. The comparison sums below run over **all** positive integers prime to $W$, including those with a repeated prime. Put

```math
I=\sum_m y(m)^2/m,\quad J_1=\sum_m y(m)/m,\quad
 T=\frac{k J_1^2}{w V I},\quad M_d=I^{k-d}J_1^{2d}.
```

With $\epsilon=10^{-5}$ and $\mu=2/.54199+.00035$, we will show

```math
\begin{split}
 T&>1158,\qquad \sum_n P(n)^2\le (1+\epsilon)N M_0,\\
 (1-\epsilon)T/k\ \le\
 \frac{\sum_n P(n)^2 1_{T_i(n)\ {\rm prime}}}{N M_0}
 &\ \le\ (1+\epsilon)T/k,\\
 \frac{\sum_n P(n)^2 1_{T_i(n),T_j(n)\ {\rm prime}}}{N M_0}
 &\ \le\ \mu(T/k)^2 \qquad (i\ne j).
                                                               \tag{1}
\end{split}
```

The second line estimates a single prime. The last line is an upper bound using only the prime in the first coordinate and a sieve on the second one.

## Size and concentration

We use the finite Mertens bounds in [Rosser and Schoenfeld, Theorem 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7), as on [Peng pp. 7 and 9](https://hexagonmath.org/pdf/2612.00039v1#page=7). In particular $1/w\le4\log Z\le k^2$. For $t\ge0$,

```math
\left|\sum_{\substack{\log m\le t\\(m,W)=1}}\frac1m-wt\right|
 \le\sum_{d\mid W}\frac{1+\log d}d\le k^4.
```

Expand the coprimality indicator and use the elementary harmonic bounds when $d\le e^t$ and $t<\log d$ otherwise. The last bound uses $\prod_{p\le Z}(1+1/p)\le1/w$ and $\sum_{p\le Z}(\log p)/p\le2\log Z$. Integrating against the two decreasing functions gives

```math
\left|I-wh\,Y/(Y+h)\right|\le k^4,\qquad
 \left|J_1-wh\log(1+Y/h)\right|\le k^4 .
```

The indicator at the endpoint is included by averaging indicators of closed subintervals starting at zero. We have $k^4/(wh)<10^{-20},\ h/Y<10^{-20}$ and
$\log k-10<\log(1+Y/h)<\log k$, since $2\,772\,000<\log k<2\,773\,000$. Thus $I/(wh)$ differs from one by less than $10^{-10}$ and

```math
wh(\log k-11)<J_1<wh(\log k+1),\qquad
     T>\frac{.00042(\log k-11)^2}{(1+10^{-10})\log k}>1158 .
```

Mark a set $E$ of $d\le2$ labels and set all their hit indicators in $P$ to zero, calling the result $P_E$. Consider a reference pairing of rows for $P_E^2$. Each side gets $1/p$ at a marked assignment. An ordinary assignment must occur at the same label on both sides and then gives $1/p$ just once. All other entries vanish except for two blanks, which give one. Denote this nonnegative sum including the two row coefficients by $R_E$. Dropping restrictions gives $R_E\le M_d$. Conversely, sample independently $k-d$ ordinary integers with law $y^2/(mI)$ and $2d$ marked integers with law $y/(mJ_1)$. If their entire product is squarefree and at most $X^\delta$, this is a term of $R_E$ with the corresponding weight after multiplying by $M_d$.

For either law the probability of divisibility by $a$ is at most $1/a$, by monotonicity. The chance of a repetition is at most $(k+3)^2\sum_{m>Z}m^{-2}<10^{-12}$. An ordinary logarithm has mean at most $hJ_1/I$ and second moment at most $h^2(wY+k^4)/I$. This uses $t/(1+t/h)\le h$. So the ordinary sum has mean below $.000421V$ and variance below $1.01khY$. The other at most four logarithms cost $4Y$. Chebyshev's inequality gives

```math
\Pr(\log\text{ product}>\delta V)
 \le\frac{1.01khY}{(.000038 V)^2}<10^{-11}.
```

In particular $(1-10^{-9})M_d\le R_E\le M_d$.

## The independent residue model

For each prime $Z<p\le e^Y$ independently choose a residue avoiding all marked roots. A given ordinary root has probability $1/(p-d)$ and the different roots at that prime are disjoint. The expectation of $P_E^2$ differs from $R_E$ by at most $10^{-9}M_d$.

At a single prime take the matrix of local expectations indexed by the assignments of the two rows, with blank allowed. Marked factors are constant $1/p$. The ordinary mean is $1/p-1/(p-d)$, a matched ordinary product has mean $1/p^2+(1-2/p)/(p-d)$, and a mismatched ordinary product has mean $1/p^2-2/(p(p-d))$. All matrix entries differ from their reference entries by at most $10/p^2$. Expand each local matrix as reference plus error. For a term with errors on a nonempty set of primes delete these primes from both rows. This can only increase $b$ and leaves nonnegative reference entries everywhere else. For each deleted prime sum the absolute errors over at most $(k+1)^2$ pairs of assignments. The product of $1+10(k+1)^2/p^2$ is below $1+10^{-9}$. This proves

```math
(1-10^{-8})M_d\le {\bf E}_E P_E^2\le (1+10^{-8})M_d.           \tag{2}
```

## Counting the mass and single primes

Expand $P_E^2$ by the ordinary hit indicators. The result is a sum of tests of the form "one specified ordinary root at each prime of $q$" with $q\le X^{2\delta}$ squarefree and prime to $W$. Conflicting hits are zero and repeated identical hits reduce to a single one. For a fixed $q$ and choice of roots, the absolute coefficient is at most

```math
3^{\omega(q)}(1+V)^{2k}.                       \tag{3}
```

Indeed at each prime of $q$ the hit can come from just the first row, just the second, or both. The specified assignments are then fixed. Each remaining assignment in each row contributes its reciprocal, so even allowing every remaining coordinate separately up to $X^\delta$ gives the harmonic factor in (3). For a bound summed in absolute value over all tests one can instead use
$X^{2\delta}(1+V)^{4k}$, since each row contributes at most $\prod_i\tau(m_i)$ to the expansion and we can multiply by $X^\delta/\prod_i m_i$ before summing.

For $d=0$, progression counting gives $N{\bf E}_{\varnothing}P^2$ with rounding error at most the latter bound. For $E=\{i\}$, sum $P_E^2\Lambda(T_i)$. The variable $T_i$ runs through exactly the class

```math
c=A_i n_0+b_i\bmod F,\qquad F=A_i W,\qquad
   \varphi(F)=A_i\varphi(W)
```

in $(x_-,x_+]$, $x_\pm=A_i c_\pm X+b_i$, $c_-=6.997,\ c_+=6.999$. The class is reduced and all the specified roots in (3) are units. Apply (6) at both endpoints for each test modulo $Fq$. The main term is $(N/w){\bf E}_{\{i\}}P_E^2$. The total error, including removal of higher prime powers, is at most

```math
X^{2\delta}(1+V)^{4k}
 \left(2\cdot10^8(10DX)^{31/32}\log(2000 F X^{2\delta}DX)
          +100\sqrt{10DX}\,(1+V)^2\right) < X^{.98}.
```

The same absolute estimate covers mass rounding. Here $X<x_\pm<10DX,\ \log F\le\log D+Z\log Z<2^{k^{1.6}}$, and (D1) of [the distribution argument](distribution.md) applies with either endpoint. In particular these errors are below $10^{-9}N$. At a prime value, $P_E=P$ and $V<\log T_i<(1+10^{-9})V$. Use (2) and $M_1/(w V M_0)=T/k$ to obtain the first two estimates in (1).

## Two labels without discarding the overlaps

Take $E=\{i,j\}$. Use the progression for $T_i$ as before. In the model select a unit for $T_i$ independently at each prime $Z<p<z=X^{1/4}$. A hit on label $j$ has probability $g_p=1/(p-1)$. We use a nonnegative upper sieve $U$ for no such hits, splitting at $y_0=X^{10^{-12}}>e^Y$. Write $U=U_1 U_2$ on the two ranges $Z<p<y_0$ and $y_0\le p<z$. The long-range factor $U_2$ is independent of $P_E$. The short-range factor needs care since the rows can also use the small primes.

Let $H$ be the exact set of hits on $j$ in the first range. At $p\in H$ all ordinary indicators must vanish. Under the independent model in (2) with **both** marked labels avoided, the probability all ordinary indicators vanish at that prime is

```math
1/t_p=1-(k-2)/(p-2).
```

Conditioning on their vanishing reproduces the ordinary indicators at the hit, and away from $H$ the original conditional distributions already agree. Since the square is nonnegative, its conditional expectation at $H$ is therefore at most ${\bf E}_E P_E^2\prod_{p\in H} t_p$. This even holds at primes above the polynomial cutoff by including unused variables. Thus, for any nonnegative $U_1(H)$,

```math
{\bf E}\big[P_E^2 U_1\big]\le
 {\bf E}_E P_E^2
 \prod_{Z<p<y_0}(1-g_p+t_p g_p)\,{\bf E}_{g'} U_1,\qquad
 g'_p=\frac{t_p g_p}{1-g_p+t_p g_p}=\frac1{p-k+1}.              \tag{4}
```

Here $g'$ denotes an independent Bernoulli model. The product is at most $1+10^{-9}$ by summing $4k/p^2$. In fact the product cancels exactly against the change in the local factors $1-g'_p$. This direct conditioning is useful because the coefficient bounds alone would be expensive for controlling common primes.

### Short range

Set $D_s=X^{.000004}$. Write $l(r)=\prod_{p\mid r}g'_p/(1-g'_p)$ for squarefree products in the short range and $G=\sum_{r\le\sqrt{D_s}}l(r)$ over such products. Use the Selberg square

```math
U_1(H)=\left(\sum_{\substack{d\le\sqrt{D_s}\\ p\mid d\Rightarrow p\in H\\d\ {\rm squarefree}}}\lambda_d\right)^2,\qquad
 \lambda_d=\frac{\mu_{\rm M}(d)}{G\prod_{p\mid d}(1-g'_p)}
    \sum_{\substack{r\le\sqrt{D_s}/d\\(r,d)=1}} l(r),
```

where $\mu_{\rm M}$ is the Möbius function. It is one for $H=\varnothing$ and $|\lambda_d|\le1$ by including all products of $r$ with divisors of $d$ in $G$. Its expanded coefficients are bounded by $3^{\omega(t)}$ on squarefree $t\le D_s$. For the expectation, the kernel $g'([d,e])$ equals $g'(d)g'(e)\sum_{r\mid(d,e)}1/l(r)$, using multiplicative extension. The inner sum $\sum_{r\mid d}\lambda_d g'(d)$, over multiples of $r$ in the support, is $\mu_{\rm M}(r)l(r)/G$ by Möbius inversion. Hence ${\bf E}_{g'}U_1=1/G$.

Multiplying $G$ by $\prod(1-g'_p)$ gives the probability the product selected in this model is at most $\sqrt{D_s}$. The expected logarithm is at most $4\log y_0$ since $g'_p\le2/p$. The probability is thus at least $1-2\cdot10^{-6}$ by Markov. Combining with (4), the exact identity
$(1-g_p+t_p g_p)(1-g'_p)=1-g_p$ gives

```math
{\bf E}[P_E^2 U_1]\le
         \frac{{\bf E}_E P_E^2}{1-2\cdot10^{-6}}
         \prod_{Z<p<y_0}(1-g_p).                                \tag{5}
```

### Long range

Use the upper Rosser weight of [Peng §4.2](https://hexagonmath.org/pdf/2612.00039v1#page=7) with $D_b=X^{.54199}$. For a squarefree product of decreasing primes $p_1>\ldots>p_r$ in this range the coefficient is $(-1)^r$ if every odd index $i$ passes $p_1\cdots p_{i-1} p_i^3<D_b$, and zero otherwise. Include the empty product. The sum $U_2$ over divisors of the hits is one on no hits and nonnegative otherwise. Indeed the discarded subsets with fixed first failed odd prefix have signed sum zero if a smaller hit is available and $-1$ otherwise.

Put $s=4\cdot.54199$. By [Bordignon, Johnston and Starichkova, Proposition 13](https://arxiv.org/pdf/2207.09452v6#page=14) and [Table 1](https://arxiv.org/pdf/2207.09452v6#page=5),

```math
{\bf E}U_2 \le \big(2e^{\gamma_{\rm E}}/s+106\cdot 10^{-8}\big)
                   \prod_{y_0\le p<z}(1-g_p).
```

Indeed $2<s<3$, so $e^2h(s)\le1$. For $y_0\le a<b\le z$, the product of $(1-g_p)^{-1}$ on $[a,b)$ is at most
$(\log b/\log a)(1+10/\log^2 a+10/a)$ by the Mertens bounds as on Peng p. 7. For $1<a<y_0$ the dimension condition follows by starting at $y_0$ or using an empty product. This allows $10^{-8}$ in that condition. Finally

```math
\prod_{Z<p<z}(1-g_p)
 \le \frac{4e^{-\gamma_{\rm E}}}{wV}(1+10^{-8})
```

by $1-g_p\le 1-1/p$ and the same bounds (the possible endpoint prime is absorbed). Hence (2) and (5) give

```math
{\bf E}[P_E^2 U]\le (2/.54199+.0001) M_2/(w V).                \tag{6}
```

## Transferring the pair bound

We have the pointwise majorization

```math
P^2\,1_{T_i,T_j\ {\rm prime}}\le P_E^2\,\Lambda(T_i)\,U/V.
```

At two primes the polynomial is unchanged and $U=1$, and elsewhere the right side is nonnegative. Use the expansion (3) in the $T_i$ coordinate. The auxiliary labels use only the $k-2$ ordinary roots and the sieve modulus $t$ tests the root for $j$. The roots are exactly those computed in [the construction](geometry.md), with denominators and all required determinants supported on the primes of $F$. Their heights are at most $F$ since $c_i<k^{1000k^2}<W$. For the latter inequality apply Bertrand's postulate in the disjoint dyadic intervals up to $Z$, giving $\log W>\tfrac14(\log Z)^2$. If $q,t$ share a prime, the contribution is identically zero, both in the counting problem and in the model, since the roots differ there. For disjoint moduli the additional model probability is exactly $1/\varphi(qt)$ for the joint specified classes. This handles all overlaps before applying (D).

For clarity, check well-factorability of the signed expansion of $U$. We use [Peng Lemma 4.1](https://hexagonmath.org/pdf/2612.00039v1#page=7) with the following substitutions. Take $B_0=10^{18}$ and divide all the coefficients by $\mathcal A=(100V)^{4B_0}$. Use just the short Selberg square and the long Rosser weight. There is no other short weight. For either $x=x_\pm$, any split of $x^{.542}$ first has room for $D_s$ in its larger capacity. The product of the remaining capacities is at least $X^{.541996}$. Every supported Rosser tuple has at most $B_0$ primes since each is at least $X^{10^{-12}}$, and

```math
p_1\cdots p_{i-1}p_i^2<D_b
```

also for even $i$ by the preceding odd test. Replacing primes by upper endpoints of dyadic boxes increases the left side by at most $2^{B_0+2}<X^{.000006}$. Thus one can assign each successive prime slot to a capacity that fits it. Failure at the first such slot would contradict the displayed bound on multiplying the two remaining capacities.

Keep only boxes meeting the support, encode the ordering and odd-prefix inequalities with the finite Fourier expansion of pp. 7–8, replacing its scale by $X$ and the cutoff by $D_b$. In particular rounding $\lceil X^3\rceil\log p$ to integers and using the cutoff $\lceil D_b\rceil-1/2$ separates adjacent integer products, since their logarithm distance from the cutoff exceeds $1/(4X)$ near it. There is no wrap in testing the indicated intervals via residues modulo $\lceil X^6\rceil$. For tuples of $r$ primes the boxes and interval Fourier costs are bounded by $(2V)^r(10V)^{2r}$. Their sum is at most $\mathcal A$. Each of the two factors for a fixed frequency is bounded by $\tau^{B_0}$ on squarefree products by counting permutations of its slots. Including the short square in the larger factor costs at most $4^{\omega}$ by the expanded coefficient bound. This proves (7) at each required level, independently of the ordinary-root coefficients of (3).

Apply (D) separately at both endpoints and for at most $2V$ dyadic intervals of $q$, dividing (3) by $(1+V)^{2k}$. Here $q\le X^{.00092}\le x^{.00092}$ and the scale and modulus conditions follow from $V>2^{9000J k^2}$ and the bound on $\log F$. The resulting total error before division by $V$ is at most

```math
40VDX\mathcal A(1+V)^{2k}e^{-V^{1/100}/4}
       <10^{-9}N/V
```

by (D1) or direct logarithms. The main term is exactly $(N/w){\bf E}[P_E^2 U]$ by the common-class calculation. With (6) we get the last bound in (1) using $M_2/(w^2 V^2 M_0)=(T/k)^2$.

## Why eight groups must be occupied

Write $\langle f\rangle=\sum_n P(n)^2 f(n)/(N M_0)$. Let $C_g(n)$ count prime values in group $g$, and $C=\sum_g C_g$. If at most seven groups are occupied at every $n$, two Cauchy inequalities and (1) give

```math
(1-\epsilon)^2 T^2
 \le \langle C\rangle^2
 \le 7\langle 1\rangle \left\langle\sum_g C_g^2\right\rangle
 \le 7(1+\epsilon)\left((1+\epsilon)T+\mu T^2/26\right).
```

Indeed there are fewer than $k^2/26$ ordered pairs of distinct labels within groups. This is impossible since

```math
(26/7)(1-\epsilon)^2-(1+\epsilon)
       \big(26(1+\epsilon)/1158+\mu\big)>.0012 .
```

The resulting simultaneous occupancy is exactly what [the last step of the construction](geometry.md#the-common-interval-and-the-exclusion) uses.
