# Estimates for the actual sample

Fix the [sample](Sample.md) and [scores](Scores.md). We prove

```math
\begin{split}
 |[H^2]-\mathcal P|,\quad |[S_1H]-\mathcal P|,\quad
          |[D_1]-\mathcal N|&<.0005,\\
 \left[\sum_{i\ne j,\ g_i=g_j}P_i R_{ij}^2\right]
          &\le 1.00034\,\mathcal U(.179438)+.0005 .
\end{split}
```

Use the same denominator $8tN_0 I^k$ in all four brackets. Sections 1–3 adapt the [G34 transfer](../g34/Estimates.md) with the shorter tuple, the actual short product in the second test and the new tolerances. The dependence of the square on the short variables is treated in §§4–5.

## 1. Harmonic sums and tails

For $w'=\varphi(W')/W'$, $1-1/(2k)<w'/w\le1$, since even the possible omitted prime exceeds $2k$. Also $w^{-1}\le e(1+\log W)<V^{.001}$ by the Euler product over the divisors of $W$ and $\prod_p(1-p^{-2})^{-1}<e$. For every $u\ge0$ the harmonic sum through $e^u$ coprime to $W$ differs from $wu$ by at most $(1+\log W)^2$. Indeed expand over $d\mid W$; the difference from $u/d$ before insertion of the Möbius sign is at most $(1+\log d)/d$, even when $d>e^u$. Thus no error exponential in the number of primes of $W$ is needed. For $W'$ subtract $1/p_*$ times the same sum at $u-\log p_*$ if necessary, using zero for negative arguments. The extra main-term discrepancy is at most $(\log p_*)/p_*$. The resulting absolute difference from $w'u$ is below $V^{.01}$.

Let $\rho=w'/w$, with $1-10^{-12}<\rho\le1$. For $0\le v\le1$, the sum through $X^v$ on the squarefree support, divided by $R=wV$, differs from $\rho v$ by less than $10^{-50}$. In fact the nonsquarefree loss is at most a fraction $\sum_{p>Z}1/p^2\le1/Z$ by division by $p^2$, since $W'$ contains every prime through $Z=k^5$. The same relative bound for square factors applies to the decreasing short weights. In particular $R/G(\alpha)\le19$ on the required range.

Write $q_0=1+Yk/c>8\cdot10^{10},\ \lambda=\log q_0$. Partial summation gives

```math
|I-w'h(1-1/q_0)|,\quad |J-w'h\lambda|\le 2V^{.01}.
```

Hence $I,J>V^{.9},\ 0<\kappa<1$ and

```math
8t=\frac{\rho c\lambda^2}{1-1/q_0}(1+\theta),\quad
 |\theta|<10^{-30},\qquad .22964549<t<.22964551 .
```

Here and below the rational checks include both extreme values of $\rho$ using $1-1/(2k)<\rho\le1$. We never raise an approximate value of $I$ to the $k$-th power.

Take up to $k$ independent short arguments with probabilities $y(m)^2/(mI)$ on all integers coprime to $W'$. For $u_m=(\log m)/V$, the total mean is less than $\mu=.070092$, and the total of the second moments is below $\sigma^2=.0000013051$. Indeed

```math
k\,\mathbb E u_m=c(J/I-1),\qquad
       k\,\mathbb E u_m^2\le\frac{cY}{1-1/q_0}(1+10^{-30})
```

by $u_m^2y^2\le (c/k)^2$ and the harmonic sum on the short support. For $g=\delta-2Y-\mu>0$, the probability that the sum exceeds $\delta-2Y$ is at most

```math
\exp\left(-g^2/(2(\sigma^2+Yg/3))\right)<e^{-37}<10^{-16}.
```

For example expand the exponential of a centered variable of modulus at most $Y$ at $0<z<3/Y$. The terms of order at least two are bounded in expectation by $z^2\operatorname{Var}(u_m)/(2(1-zY/3))$, using $j!\ge2\cdot3^{j-2}$ for $j\ge2$. Multiply the bounds and use Markov with $z=(\delta-2Y-\mu)/(\sigma^2+Y(\delta-2Y-\mu)/3)$. This leaves room for two extra evaluated short arguments.

## 2. Replacing congruence counts

For each of the four products expand into squarefree congruence tests. In a product marked at $i$, replace any factor there by its value at a prime before expanding. Likewise, the occurrence of $j$ in $R_{ij}$ that has already been evaluated is a scalar. The fresh polynomial at $j$ is an ordinary variable. For each prime divisor of the combined modulus $d$, hits involving different roots vanish, and identical root indicators reduce to one. We have the following upper exponents of $X$ for $d$.

| Product | Bound | Value or upper bound |
|---|---:|---:|
| $H^2$ | $2(\delta+b+2Y)$ | .6058 |
| $P_iF_iH$ | $2\delta+L+b+3Y$ | .49835 |
| $P_i F_i^2$ | $2(\delta+L+Y)$ | .3909 |
| $P_i R_{ij}^2$ | $2(a_*+Y)$ | .49996 |

In the last row $r+s+Y+(a_*-r-s)=a_*+Y$ bounds the length of **each term**. The older evaluated variable at $j$ adds no root. Even after the new length is chosen the test has one squarefree variable per unevaluated label per row.

The total absolute coefficient for $d$, including sums over labels and root assignments, is at most

```math
(1+V)^{3k}(4k)^{\omega(d)}.                \tag{5}
```

For each prime of $d$ choose a label and a nonempty subset of the two polynomials to supply its root. At most $3k$ choices suffice. The other parts of the squarefree variables contribute reciprocal weights. After the selected divisors are fixed, summing those parts independently through $X$ costs at most $1+V$ per coordinate. This includes any additional constant at a prime already selected by another label. The bounds are $1$ on the short weights and $\kappa$, $7$ on $B(A)$, $1.5$ on the score coefficients and 1 on $1/G$, and $1+V$ on $J$. Even allowing two extra scalar coordinates per polynomial, both marked labels, and at most $(1+k)^6$ choices of long sets, these costs fit within the remaining power of $1+V$. This proof does not need different coordinates to be coprime.

For $H^2$, the error in counting a congruence is at most one. The total error is at most $X^{.6058}(1+V)^{15k}<X^{.607}$, since $\sum_{p\le X}1/p\le3\log(1+V)$. The main term is $N_0$ times expectation in independent uniform residues at the primes outside $W'$.

For each prime-tested product initially weight the prime by $\log T_i/V$. Use (5) at each fixed $i$ and the [estimate (D)](Sample.md#4-weighted-progression-estimate) at both endpoints, even if this pays the estimate $k$ times. All specified roots differ from that of $i$. The resulting class for $T_i$ modulo $\mathfrak{q}_i d$ is reduced since the fixed residue is reduced and the determinant condition holds. The main term at that label is

```math
\frac{.01 A_i X}{V\varphi(\mathfrak{q}_i d)}
                    =\frac{N_0}{R\varphi(d)} .
```

This gives $N_0/R$ times expectation in independent residues, with the root of $i$ excluded at each prime. The total error is at most $4kDX\exp(-.2 V^{.1})$. After division by $8tN_0 I^k$, both types of errors are below $V^{-50}$, using $\log(DW)<V^{.001}$. The prime logarithm is removed in §5.

## 3. A local comparison valid for signed coefficients

Compare each expectation with a diagonal rule on the unevaluated labels. At a prime $p>Z$ in the expansion let each row specify the subset of labels whose variable contains $p$. The reference entry is $p^{-|A|}$ when both subsets are the **same set** $A$, including the empty set, and zero otherwise. This includes all multi-label matches, so the reference calculation factors freely over labels even if their arguments have a common prime. The actual entry is the expectation of the indicated product of centered factors. The sum of the absolute differences over **all** entries is at most $100k^2/p^2$.

Here are details of that bound. Put $e=0$ for uniform residues or 1 if the root of the marked prime has been removed. A singleton at one side only has mean $1/p-1/(p-e)$. The matched entry is $1/p^2+(1-2/p)/(p-e)$. The total error in these cases is at most $8k/p^2$. For subsets with $l\ge2$ different labels in their union, at most one root occurs. With no root the absolute product is at most $p^{-l}$. With a given root it is at most $p^{1-l}$, and this root has probability $1/(p-e)$. The absolute contribution of the reference entry is at most another $p^{-l}$ per pair. Thus the sum of absolute differences for all these pairs is bounded by

```math
\sum_{l\ge2}\binom{k}{l}3^l(2+2l)p^{-l}<90 k^2/p^2.
```

In the rows for $R_{ij}$ the sole unevaluated variable at $j$ is the fresh one. There is no assumption of independence of labels at a prime.

Expand as reference plus difference. In each term containing at least one difference prime, take absolute values, **remove the lower long cutoffs** and bound configuration coefficients by their suprema. Also drop the total caps. Delete all difference primes from the unevaluated arguments. The short weights can only increase. The upper cutoffs remain valid after deletion if we enlarge each long support and the fresh support to $m\le X$. Before deletion use $1/G(a_*-s-r)\le19/R$ on the original domain. The marked scalar sums are bounded by $J$ for a short occurrence or $2J$ for a long one, by §1. The leftover reference factors are nonnegative. The deleted-prime cost, summing the local errors, is at most

```math
\prod_{p>Z}(1+100 k^2/p^2)-1\le\exp(100k^2/Z)-1<2\cdot10^{-33}. \tag{6}
```

We detail a common envelope after normalization. At an ordinary matched label the cost divided by $I$ is 1 for short against short, at most $\kappa J/I=p_0$ for mixed status and at most $2\kappa^2R/I=2p_0$ for two long occurrences. Summing over all status choices thus costs at most $(1+6p_0)^k\le e^{6\cdot8t}<10^5$. A marked $i$ costs at most $2p_0$ including the $1/R$ prime factor, before allowing two possible statuses if it occurs in $H$. At a fresh label $j$, bounding the two evaluated scalars and summing the fresh matched divisor gives at most $(2J)^2(19/R)^2(2R)/I=2888p_0$ per status choice. Allow four choices there. Sum over at most $k$ marks of either type, pay at most $7^2$ for the two coefficients and use $kp_0=8t<2$. This gives an envelope below $10^{15}$ for each bracket, including all status choices. Multiplication by (6) leaves less than $2\cdot10^{-18}$. This deletion uses the original upper bound on the reciprocal **before** removing factors from the short product. No continuity in the arguments, label independence at one prime or positivity of the signed coefficients is needed.

## 4. Reference calculation with the common short total retained

In the reference terms all ordinary arguments now agree, short or long. After removing any evaluated variables at $i,j$ and the fresh divisor, the two sides have the same ordinary short total $r$ and long total $s$. In the fresh product, summation over the matched divisor therefore gives exactly

```math
\frac{1}{G(a_*-r-s)^2}\sum_{d\le X^{a_*-r-s}}^*1/d
                                  =\frac{1}{G(a_*-r-s)} .
```

Keep $r\le\delta$ here. Remove the short cap on the other three products, and the additional restrictions on any evaluated short arguments in all four. The change is supported on $r>\delta-2Y$. This is a statement about matched arguments only. It would be wrong to treat both independent evaluations at $j$ as unrestricted scalars in the original polynomial.

Here is one absolute bound for estimating such changes. The measure of long arguments with $0<x\le b$, relative to $R$, is at most .215. At ordinary labels the aggregate after summing statuses costs at most
$(1+.215p_0)^k<2$. This bound works with the ordered relaxation also, by the exponential series. A marked $i$ contributes $p_0$ (up to $1+.215$ if it has an evaluated variable), and its $k$ choices cancel the normalization $8t$. At $j$ both evaluations and the matched fresh sum together cost at most $19(1+.215)^2p_0$, with at most $K$ choices, $Kp_0<.23$. Pay $7^2$ once for both coefficient suprema together. Even allowing for all these factors simultaneously gives a bound below $10^4$, with or without the cap. For the unmarked product omit both marks and use $8t>1$. Thus the above cap changes cost at most $10^4\cdot10^{-16}$ per bracket, by §1. Restoring nonsquarefree short terms after matching, including evaluated short scalars, costs at most $10^4(k+4)/Z$, by the same absolute estimate and the union bound. All remaining short expectations now use the exact independent law of §1.

For a long variable, define the measure

```math
\nu=\frac1R\sum_{X^Y<m\le X^{Y+b}}^*
              \frac{\delta_{(\log m)/V-Y}}{m}.
```

Change $R/G(\alpha)$ first to $1/(\rho\alpha)$ at cost below $10^{-46}$ per appearance, using §1. Change each $\nu$ to $\rho\,dx$, by integration by parts on $(0,b]$. For clarity, there are at most two ordinary long matches and at most two scalar long evaluations. The discrepancy on intervals is below $2\cdot10^{-50}$, with the endpoint convention of the sum. For fixed other arguments a coefficient $f$ has one support interval, supremum 1.5 and interior slope of magnitude below 10. A coefficient $B$ is a sum of at most ten such terms with one additional cutoff, and the reciprocal is bounded by 19 with derivative in a long variable bounded by 400 wherever it is used. Consequently the supremum plus variation, including all cutoff values, of the product of two coefficients, their support indicators and at most one reciprocal, is below $10^7$. This also handles the square with a fixed short total. Replacing one measure at a time costs less than $10^{-40}$ for each group and status pattern before the label factors. The sum of those factors after normalization is below $100(1+kp_0)^4<10^4$, since each ordinary long match and each of the at most two marks costs $p_0$, with at most four status choices at the marks. When a marked variable in $H$ is long, the mark accounts for that label once. Thus the total error of these replacements is less than $10^{-35}$.

There are at most four factors $\rho$ and at most one $\rho^{-1}$. Replacing all by one costs below $10^4\cdot10^{-11}$. No such replacement is made in $I^k$ or in $p_0$. In each term there are at most three **distinct labels to choose**. These are the at most two long labels in $H^2$, the mark and up to one other long label in either $S_1H$ or $D_1$, or two marks and one other long label in the fresh product. Within each group one uses falling factorials. Relative to $K$ per choice, the total loss is at most $3/K$ by a union bound on coincidences. This includes the correction for a label unavailable as a short mark because it is already long. The absolute error is below $10^4\cdot3/K<5\cdot10^{-7}$. Dividing ordered choices by the corresponding factorials for unordered sets gives the rates and the two expectations (4) in [Scores](Scores.md).

## 5. Convexity and removal of prime logarithms

In the upper square take the actual mean $m_0$ of $r$ for the number of ordinary short labels in the given configuration. It is at most $\mu=.070092$, with variance at most $\sigma^2$. Put $D_0=a_*-s-m_0$. On $r\le\delta$,

```math
\frac{1}{a_*-s-r}
 =\frac1{D_0}+\frac{r-m_0}{D_0^2}
      +\frac{(r-m_0)^2}{D_0^2(a_*-s-r)} .
```

For $r>\delta$ the first two terms together are positive, so their integral over the retained range is bounded above by their unrestricted expectation $1/D_0$. Use $s\le L$ and $d=a_*-\mu=.179438$. Each expectation (4) is bounded above by

```math
\frac{1}{d-s}+\frac{\sigma^2}{(d-s)^2(a_*-s-\delta)}
 \ \le\ \frac{1.00034}{d-s}.
```

We use this **after combining the signs** at the evaluated label. With no other long label the two scalar choices at $j$ have the same short law and combine to the nonnegative factor $(1-L)^2$. With one other long label there is just the factor from the two short evaluations and the square of one line. Hence no negative term was multiplied by an upper bound in this step. The checks enclose the largest relative correction by 1.000331. A substitution of the mean alone would give the wrong direction.

Finally $1\le\log T_i/V\le1+\log(2D)/V<1+k^{-4}$ on the sample. For the marked squares it suffices to remove this weight for an upper bound. The weighted estimates and [rates](Scores.md) give both $[D_1]$ and $[H^2]$ below 3. Thus in the mixed term the absolute change is at most

```math
k^{-4}\left[\sum_i P_i|F_i H|\right]
                      \le k^{-4}\sqrt{k[D_1][H^2]}<10^{-20}.
```

Adding all losses gives less than .0005 per bracket as claimed. For the fixed-length comparison with $a_*-\delta-s$ the fresh reciprocal is constant in $r$. The ordinary cap can then be removed at the same tail cost as in the other products. This gives $\mathcal U(a_*-\delta)$ for that reference calculation.
