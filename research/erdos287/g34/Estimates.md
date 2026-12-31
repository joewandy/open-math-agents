# From divisor sums to the three rates

The [sample](Sample.md) and [scores](Scores.md) are fixed. We prove that the following four differences are each less than .00002 in absolute value.

```math
[H^2]-\mathcal P,\qquad
 [S_1 H]-\mathcal P,\qquad [D_1]-\mathcal N,\qquad
 \left[\sum_{i\ne j,\ g_i=g_j} P_i R_{ij}^2\right]-\mathcal U.        \tag{4}
```

All four brackets use exactly the same denominator $5tN_0 I^k$. We keep the order of multiplication and summation in the signed expressions.

## 1. Harmonic sums and tails

For $w'=\varphi(W')/W'$, $1-1/(2k)<w'/w\le1$, since even the possible omitted prime exceeds $2k$. Also $w^{-1}\le e(1+\log W)<V^{.001}$ by the Euler product over the divisors of $W$ and $\prod_p(1-p^{-2})^{-1}<e$. For every $u\ge0$ the harmonic sum through $e^u$ coprime to $W$ differs from $wu$ by at most $(1+\log W)^2$. Indeed expand over $d\mid W$; the difference from $u/d$ before insertion of the Möbius sign is at most $(1+\log d)/d$, even when $d>e^u$. Thus no error exponential in the number of primes of $W$ is needed. For $W'$ subtract $1/p_*$ times the same sum at $u-\log p_*$ if necessary, using zero for negative arguments. The extra main-term discrepancy is at most $(\log p_*)/p_*$. The resulting absolute error relative to $w'u$ is below $V^{.01}$.

In particular the sum over squarefree arguments through $X^v$, divided by $R=wV$, differs from $v$ by less than $10^{-55}$ for $0\le v\le1$. In fact the nonsquarefree loss is at most a fraction $\sum_{p>Z}1/p^2\le1/Z$ by division by $p^2$, as $W'$ contains every prime through $Z=k^5$. The discrepancy on intervals is thus below $2\cdot10^{-55}$. The same division argument applies to both decreasing short weights.

Write $q=1+Yk/c$, $\lambda=\log q$. Partial summation with $y,y^2$ gives

```math
|I-w'h(1-1/q)|,\ |J-w'h\lambda|\le2V^{.01}.
```

Therefore $I,J>V^{.9},\ 0<\kappa<1$ and

```math
\left|5t/(c\lambda^2)-1\right|<10^{-20},
 \qquad .72092110<t<.72092111 .
```

Here $q>10^{60}$ and the rational check encloses the real logs. Only single-coordinate estimates use the approximate values for $I,J$. The $k$-fold normalizer is the exact power $I^k$.

Consider up to $k$ independent short variables with probabilities $y(m)^2/(m I)$ on all arguments prime to $W'$. For $u_m=(\log m)/V$ the sum of their means is less than $\mu=.025845$, and the sum of their second moments is less than $\sigma=.000000000189$. For the first use

```math
k\,\mathbb E u_m= c(J/I-1).
```

For the second use $u_m^2 y^2\le(c/k)^2$ on the support and the harmonic sum through $X^Y$, giving at most $cY(1+10^{-20})$ after multiplication by $k$. The probability of exceeding $\delta-2Y$ is at most

```math
\exp\left(-\frac{(\delta-2Y-\mu)^2}
               {2(\sigma+Y(\delta-2Y-\mu)/3)}\right)<10^{-20}.
```

For example expand the exponential of a centered variable of modulus at most $Y$ at $0<z<3/Y$. The terms of order at least two are bounded in expectation by $z^2\operatorname{Var}(u_m)/(2(1-zY/3))$, using $j!\ge2\cdot3^{j-2}$ for $j\ge2$. Multiply the bounds and use Markov with $z=(\delta-2Y-\mu)/(\sigma+Y(\delta-2Y-\mu)/3)$. The gap exponent is 48.76875. This permits even two extra evaluated short coordinates per row.

## 2. Replacing congruence counts

For each of the four products expand into squarefree congruence tests. In a product marked at $i$, replace any factor there by its value at a prime before expanding. Likewise, the occurrence of $j$ in $R_{ij}$ that has already been evaluated is a scalar. The fresh polynomial at $j$ is an ordinary variable. For each prime divisor of the combined modulus $d$, hits involving different roots vanish, and identical root indicators reduce to one. We have the following upper exponents of $X$ for $d$.

| Product | Bound | Value or upper bound |
|---|---:|---:|
| $H^2$ | $2(\delta+b+3Y)$ | $<.651$ |
| $P_iF_iH$ | $2\delta+L+2Y+b+3Y$ | .499985 |
| $P_i F_i^2$ | $2(\delta+L+2Y)$ | $<.351$ |
| $P_i R_{ij}^2$ | $2(\delta+a+2Y)$ | .499984 |

In the last row the fresh factor spends $a-s$ precisely where the remaining long variables spend at most $s+2Y$. The evaluated $j$ does not impose a moving root.

The total absolute coefficient for $d$, including sums over labels and root assignments, is at most

```math
(1+V)^{3k}(4k)^{\omega(d)}.                \tag{5}
```

For each prime of $d$ choose a label and a nonempty subset of the two polynomials to supply its root. At most $3k$ choices suffice. The other parts of the squarefree variables contribute reciprocal weights. After the selected divisors are fixed, summing those parts independently through $X$ costs at most $1+V$ per coordinate. This includes any additional constant at a prime already selected by another label. The bounds are $1$ on the short weights and $\kappa$, $7$ on $B(A)$, $1$ on the score coefficients and $1/G$, and $1+V$ on $J$. Even allowing two extra scalar coordinates per polynomial, both marked labels, and at most $(1+k)^6$ choices of long sets, these costs fit within the remaining power of $1+V$. This proof does not need different coordinates to be coprime.

For $H^2$, the error in counting a congruence is at most one. The total error is at most $X^{.651}(1+V)^{15k}<X^{.652}$, since $\sum_{p\le X}1/p\le3\log(1+V)$. The main term is $N_0$ times expectation in independent uniform residues at the primes outside $W'$.

For each prime-tested product initially weight the prime by $\log T_i/V$. Use (5) at each fixed $i$ and the [estimate (D)](Sample.md#4-weighted-progression-estimate) at both endpoints, even if this pays the estimate $k$ times. All specified roots differ from that of $i$. The resulting class for $T_i$ modulo $\mathfrak{q}_i d$ is reduced since the fixed residue is reduced and the determinant condition holds. The main term at that label is

```math
\frac{.01 A_i X}{V\varphi(\mathfrak{q}_i d)}
                    =\frac{N_0}{R\varphi(d)} .
```

This gives $N_0/R$ times expectation in independent residues, with the root of $i$ excluded at each prime. The total error is at most $4kDX\exp(-.2 V^{.1})$. After division by $5tN_0 I^k$, both types of errors are below $V^{-50}$, using $\log(DW)<V^{.001}$. The prime logarithm is removed in §5.

## 3. A local comparison valid for signed coefficients

Compare each expectation with a diagonal rule on the unevaluated labels. At a prime $p>Z$ in the expansion let each row specify the subset of labels whose variable contains $p$. The reference entry is $p^{-|A|}$ when both subsets are the **same set** $A$, including the empty set, and zero otherwise. This includes all multi-label matches, so the reference calculation factors freely over labels even if their arguments have a common prime. The actual entry is the expectation of the indicated product of centered factors. The sum of the absolute differences over **all** entries is at most $100k^2/p^2$.

Here are details of that bound. Put $e=0$ for uniform residues or 1 if the root of the marked prime has been removed. A singleton at one side only has mean $1/p-1/(p-e)$. The matched entry is $1/p^2+(1-2/p)/(p-e)$. The total error in these cases is at most $8k/p^2$. For subsets with $l\ge2$ different labels in their union, at most one root occurs. With no root the absolute product is at most $p^{-l}$. With a given root it is at most $p^{1-l}$, and this root has probability $1/(p-e)$. The absolute contribution of the reference entry is at most another $p^{-l}$ per pair. Thus the sum of absolute differences for all these pairs is bounded by

```math
\sum_{l\ge2}\binom{k}{l}3^l(2+2l)p^{-l}<90 k^2/p^2.
```

In the rows for $R_{ij}$ the sole unevaluated variable at $j$ is the fresh one. There is no assumption of independence of labels at a prime.

Expand as reference plus difference. In each term containing at least one difference prime, take absolute values, **remove the lower long cutoffs** and bound configuration coefficients by their suprema. Also drop the total caps. Delete all difference primes from the unevaluated arguments. The short weights can only increase. The upper cutoffs remain valid after deletion if we enlarge each long support and the fresh support to $m\le X$. Before deletion use $1/G(a-s)\le15/R$ on the original domain. The marked scalar sums are bounded by $J$ for a short occurrence or $2J$ for a long one, by §1. The leftover reference factors are nonnegative. The deleted-prime cost, summing the local errors, is at most

```math
\prod_{p>Z}(1+100 k^2/p^2)-1\le\exp(100k^2/Z)-1<10^{-180}. \tag{6}
```

We detail a common envelope after normalization. At an ordinary matched label the cost divided by $I$ is 1 for short against short, at most $\kappa J/I=p_0$ for mixed status and at most $2\kappa^2R/I=2p_0$ for two long occurrences. Summing over all status choices thus costs at most $(1+6p_0)^k\le e^{6\cdot5t}<10^{10}$. A marked $i$ costs at most $2p_0$ including the $1/R$ prime factor, before allowing two possible statuses if it occurs in $H$. At a fresh label $j$, bounding the two evaluated scalars and summing the fresh matched divisor gives at most $(2J)^2(15/R)^2(2R)/I=1800p_0$ per status choice. Allow four choices there. Sum over at most $k$ marks of either type, pay at most $7^2$ for the two coefficients and use $kp_0=5t<4$. This gives an envelope below $10^{20}$ for each product including all label choices. Multiplication by (6) leaves a negligible error. This argument handles both common primes in a row and prime factors shared with the fresh test. In particular it never bounds the signed projection by assuming entrywise positivity.

## 4. The reference sums and the sharp boundaries

In the undeleted reference terms only equal arguments on each ordinary label remain. Different short and long statuses cannot match. Apart from evaluated or fresh labels, the **same** short total is shared by both rows. Remove its cap and any cap involving an evaluated short coordinate, with error bounded by the tail probability in §1. In the reference terms the improved status factor is $(1+2p_0)^k<3000$. For $H^2$ pay at most 49. With a mark $i$ pay at most $4kp_0$ and a factor 7 for $H$ when present. For $R_{ij}$ the matching fresh variables have one common level. They cost exactly $1/G(a-s)$, at most $15/R$, so after summing both evaluated statuses in each row the second mark costs at most $15\cdot(1+2)^2kp_0$. These bounds, used in the corresponding products, give a common envelope below $10^9$ for the cap loss. In particular one may not simply replace a truncated evaluated argument by $J$ before this step. Restore nonsquarefree terms for the short matches and evaluated short variables at additional cost at most $10^9(k+4)/Z$. The normalizer remains $I^k$. Total cost so far in this section is below $10^{-10}$.

It remains to replace each long harmonic measure

```math
\nu=\frac1R\sum_{m>X^Y}^{*}\frac{\delta_{(\log m)/V-Y}}m
             \quad\text{restricted to }(0,b]
```

by ordinary length, and each $R/G(a-s)$ by $1/(a-s)$. The reciprocal error is at most $10^{-51}$ by §1 and $a-L>.074$. Replace it first. In a marked product the evaluated long label at the prime uses this same $\nu$ with multiplier $J$. The fresh square can have two independently evaluated long arguments at $j$ in addition to up to two ordinary long matches. There are at most four integration variables. Keep them separate until all short caps have been removed.

For specificity, with the other variables fixed, the functions to integrate are products of at most two coefficients $f$ or $B$, indicators of the displayed supports, and at most one $1/(a-s)$. A single $f$ has one interval of support, supremum 1 and interior slope below 5. Each $B$ is a sum of at most eight such terms with multipliers at most one, with one further upper cutoff. The reciprocal factor has supremum 15 and derivative below 200 on its support. Even allowing point values at the jumps, the supremum plus total variation in one variable is less than $10^7$, by the product rule for variation. Integrate by parts, changing one variable at a time. The interval discrepancies from §1 and total masses below two make the error below $10^{-43}$ per configuration of groups and statuses. For example after factoring out the ordinary long measures, each matched long label has weight $p_0$ and each evaluated prime or fresh label has weight $p_0$ before its coordinate integrations and the reciprocal factor. There are at most three ordinary long matches and two exceptional labels. Summing over these choices costs at most $100(1+kp_0)^5<10^6$, even counting their alternative statuses. This also bounds the cost of the reciprocal errors.

Finally the count of ordered distinct labels of fixed groups is a product of falling factorials. For at most five choices, replacing by $K$ per label changes the product relative to the enlarged one by at most $10/K$, including the missing short choices at a long label. This contributes less than $10^{-35}$ even with the envelope $10^{20}$. The unordered sums have factor $1/r!$. The resulting contractions are exactly (3) of [Scores](Scores.md#3-the-three-ideal-integrals).

## 5. Removing prime logarithms

On the sample $1\le\log T_i/V\le1+\log(2D)/V<1+k^{-4}$. The two nonnegative prime squares need only an upper bound, and the absolute change is at most $k^{-4}$ times their weighted values, now bounded by 4. For the mixed term, use

```math
k^{-4}\left[\sum_i P_i |F_i H|\right]
            \le k^{-4}\sqrt{k[D_1][H^2]}<10^{-20}
```

by the just obtained square bounds and [the integral evaluation](Rates.md). No bound for an individual signed coefficient is used in this removal. The losses in §§2–5 sum to less than .00002 in each of (4).
