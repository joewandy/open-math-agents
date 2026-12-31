# Direct and reversed estimates for a prime pair

> In the G41 argument, use [the direct sieve estimate](../g39/Sieve.md) for the expectation bounds and [the marked corrections](../g39/marks/Review.md). The historical constants in this note apply to their own parameters.

The following is a paper argument conditional on the distribution and transfer inputs in [Theorem](Theorem.md). The numerical integrations are finite calculations. They do not themselves establish the distribution estimates.

## Signed comparison

Take distinct labels $i,j$. Use the [G23 notation and actual pair comparison](../g23/weighted/count.md), with scale $V=\log X$. Set both labels' divisibility indicators in the short polynomial to zero, giving $P_E$. For $y=T_j(n)$, let $R$ require no prime divisors below $X^z$, $z=4/68$. Use the [same 497 nonempty coefficients](../g23/weighted/w1900.json) in millionths, and 1 at the empty tuple. For a squarefree rough $y$ record the **full** multiset $\lambda$ of bins $[l/68,(l+1)/68)$ of its prime exponent coordinates. Put

```math
A_\lambda=\sum_m c_m\prod_l{m_l(\lambda)\choose m_l(m)},\qquad
 E_\lambda=\max(0,-A_\lambda),
```

where $m_l$ counts occurrences in bin $l$. On a prime $A=1$. On all inputs $A+E\ge0$. Use the two sums with integrands $P_E^2\Lambda(T_i)RA/V$ and $P_E^2\Lambda(T_i)RE/V$. At two primes $P_E=P$ and $\Lambda(T_i)\ge V$. Extend the first term to nonsquarefree $y$ by using subsets of distinct divisors which are prime. The second needs only squarefree $y$. The repeated-factor and higher-prime-power errors of G23 remain below $X^{.98}$ and $X^{.9}$, since $z=4/68$, the support of $P_E^2$ remains $X^{.019}$, and each form value lies in $[X,X^{1+10^{-10}}]$.

Rates divide by $\mathcal M=NM_2/(w^2 V^2)=NM_0(T/k)^2$. In this normalization $N$ is sample size before rounding and $M_d=I^{k-d}J_1^{2d}$.

## Direct estimate

The nonempty tuples specify **labelled** marks. Divide by the factorials of the within-bin multiplicities and split the three positions with largest bins into 20 equal parts each, or all positions when fewer than three. Do this before ordering the realized values in tied bins. The rule in [Packing](Packing.md) may depend on the labelled cell, not on the unknown factors outside the tuple.

For marks of total exponent $t$ and chosen level $b$, use the same two-range Rosser comparison as G23. The short range is $Z<p<X^{10^{-12}}$ at .000004. The long one has level exponent $b-t$. Positive coefficients use the two upper factors with long endpoint $\min(z,(b-t)/2)$. Negative ones use zero for a discarded cell or $b-t<2z$, otherwise use $U_sL_l-(U_s-L_s)U_l$, where subscripts indicate short and long and the endpoint is $z$. This expression is below the no-hit indicator, as required before multiplying by a negative number. The support checks in Packing apply to each nonzero product.

Write $U=e^{-\gamma}F,\ L=e^{-\gamma}f$ for the two normalized linear sieve curves. The ideal direct rate $\mu$ is the signed sum of integrals of $U((b-t)/z)/z$ at positive coefficients and $L((b-t)/z)/z$ at negative ones, against $\prod d\alpha_i/\alpha_i$ with the factorial division. The empty tuple is a point evaluation. On a cell both curves have the required monotonicities. The directed calculation in [audit.py](audit.py) imports the hash-checked [G23 integrator](../g23/weightedmu/audit.py), recomputes the reference levels, and verifies each higher level separately. The proof of the curve and integration bounds in [G23](../g23/weightedmu/README.md) needs only a constant level on each cell and $1\le(b-t)/z\le10.625$ on retained cells. Both hold here, with the upper bound following from $b<.591$. The lower curve's corner at 2 is treated by zero on a straddling interpolation segment. The signed upper sum takes the higher mass for an upper contribution and the lower mass for a subtracted term.

The [integer results](price.txt) give $\mu\le3.261917688274195170<3.261918$. For the original rule the very same integrator returns 3.264671040536403091 as the upper bound. The [old lower bound](../g23/weightedmu/README.md) 3.263488723836966526 exceeds even the new upper bound. Hence this saving cannot be attributed to narrower numerical enclosures.

The [prime-sum comparison](../g23/weighted/count.md#the-direct-side) charges .00015 per absolute logarithmic volume and less than $10^{-8}$ for measure replacements. The volume including all cells is below 3 since the coefficients and bins have not changed. There are still 3279081 cells. Within each retained cell $t$ appears in exactly the previous combination, so the discrepancy estimate applies. The direct error before the distribution transfer is less than .00046.

## Reversed estimate

For the negative correction count the whole ordered list of primes, with the same multiplicity factorials. Repeated primes can be added here by positivity. Designate one **fixed labelled occurrence** as in [Packing](Packing.md#reversed-count-on-a-whole-product). Its remaining factor has coefficient at most one after division by the factorials, since prime factorization fixes the unordered list. Every other factor exceeds $x^{.055}$ at the upper endpoint scale $x$. The bounds on the unrestricted densities from [G23](../g23/weightednu/README.md) are unchanged. In particular there are 50271 negative profiles including both faces, all of length at least four. For total exponent $t_*$, $|t_*-1|\le10^{-10}$, their weighted slice density $\nu(t_*)$ is below .042397348.

To **subtract** the gain from the better price we need a lower bound on the mass of eligible profiles. For a sorted $r$-tuple $b_i$ in the eligible set put $j=68-\sum b_i$ and $m=\prod_l m_l!$. Change variables to $x_i=68\alpha_i-b_i\in[0,1]$. On the slice with $\sum x_i=j$, integration in the first $r-1$ coordinates gives volume

```math
\frac1{(r-1)!}\sum_{a<j}(-1)^a {r\choose a}(j-a)^{r-1}.
```

This follows by inclusion-exclusion on the upper faces, with boundary slices of zero volume. The uniform slice has all coordinate means $j/r$. Convexity of $\prod_i(b_i+x_i)^{-1}$ follows by taking logarithms. Thus at total 1 the contribution is bounded below by this volume times

```math
\frac{68 E_\lambda}{m}\prod_i(b_i+j/r)^{-1}.
```

[Integer summation](switch_mass.py) rounds every term down to $10^{-18}$ and gives at least .038778067151655046. The absolute Lipschitz bound of 43 from the [full calculation](../g23/weightednu/README.md) sums nonnegative bounds by profile, so it also holds on this subset. Even after subtracting $43\cdot10^{-10}$ and allowing $10^{-10}$ for prime-measure errors, the eligible rate exceeds .03877. There are 2187 profiles for which we use the old rule. Neither this count nor the number of cells is the mass.

Indeed the unrestricted count on the actual affine interval has density $\nu(t_*)/V$ per unit length before the prime-measure errors. This follows by changing $y=\prod p_i$ at fixed first $r-1$ factors, so $dy=Vy\,dt_*$. The [G23 unrestricted count](../g23/weighted/count.md#the-correction) applies separately on these profiles. Its total variation error bound applies to any subset. The alternative estimates in [Classical](Classical.md) suffice as well. Write $\nu_0\le.0424$ for the total actual unrestricted rate and $x_0\ge.03877$ for the eligible part.

In the reversed transfer upper-sieve $T_i$ with the original short upper factor and long endpoint $1/4$. At both levels $2<4b<3$, giving the ideal rate $2/b$. The prices including the original error and the conversion from $\Lambda/V$ are bounded by

```math
(2/.560+.00015)(1+10^{-9})<3.572,\qquad
 (2/.553+.00015)(1+10^{-9})<3.62.
```

The joint rate of this correction is therefore at most $3.572x_0+3.62(\nu_0-x_0)$.

## One price, with signs retained

All moving residue tests still have exactly the original linear forms. Multiply by the same auxiliary coefficients of $P_E^2$, of size at most $\tau(q)^2(1+V)^{2k}$ for a specified class, with squarefree $q\le X^{.019}$. A common prime with a main test would prescribe two distinct roots and vanishes. In each coordinate the fixed class has modulus $F=A_lW$, $\varphi(F)=A_l\varphi(W)$ with $W$ now the fixed modulus. The joint probability of compatible tests on $q,t$ is $1/\varphi(qt)$, where $t$ here denotes the main modulus. The first label has density $N/(wV)$ and the product estimate uses its actual unrestricted count divided by $\varphi(F)$. These are the normalizations of [the original transfer](../g23/weighted/count.md#transfer-at-the-fixed-and-variable-moduli).

The count of profiles and cells and the powers of $V$ are unchanged. The total error bound there,
$10^{30}VDX(100V)^{4\cdot10^{18}}(1+V)^{2k}\exp(-V^{1/100}/4)<10^{-9}\mathcal M$,
still follows from (D1) in the ranges in Theorem. This also absorbs the power errors. Allow .00047 in all for the direct error, both transfers and the separate exceptional-prime error when using the alternative argument. Hence

```math
\frac1{\mathcal M}\sum_n P(n)^2 1_{T_i(n),T_j(n)\ {\rm prime}}
 \le 3.261918+3.62(.0424)-.048(.03877)+.00047
 =3.41401504 <3.4141 .
```

See [rate](lean/G35Score.lean) for the final inequality. The joint price is a sufficient upper bound, with no claim of optimality.
