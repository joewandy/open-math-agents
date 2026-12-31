# Every possible first denominator at the higher cutoff

> In the G41 argument, use [the direct sieve estimate](../Sieve.md) for the expectation bounds and [the marked corrections](../marks/Review.md). The historical constants in this note apply to their own parameters.

**Paper claim from the named inputs in [Distribution](Distribution.md) and [Evidence](../Evidence.md).** For $k=11\cdot2^{5665}$, $J=5669$ and every integer $M\ge 2^{2^{10000Jk^2}}$, there are two consecutive integers $z,z+1$ with $2.997M/8.0001<z<z+1\le M$ omitted by every exact sum through $M$. A list ending at $M$ has a gap of three or more, regardless of its start.

This is the same cutoff and conclusion as [G35](../../g35/Theorem.md). The change is a reconstruction of its prime and product estimates for the specified signed comparison. The preprint input (22) has its own proof in [Peng v1](https://hexagonmath.org/pdf/2612.00039v1#page=26). We have checked its statement and use here. It is an external analytic dependency. It is outside the scope of the classical signed-window formalisation used on the smooth side. The original G35 result and its limitations remain recorded.

## One class at all eleven groups

Use [Setup](../Setup.md) with the following substitutions. Make eleven equal groups, $S_0=k^{900k}, S=10^6 k S_0, U=11S$, and use the same $l_i S_0$ offsets and interval widths. Then $g_iS\le h_i<(g_i+.0001)S$. The bounds on small-prime progressions and on bad large edges only need $U<k^{902k}$ and distinct positions separated by more than $S_0/2$. They therefore still give the required $D,u,c_i$ with the same bounds. Use $(2.997X,2.999X]$ in place of the old interval and $N_0=.002X/W$. The endpoints through $10DX$ satisfy all the displayed scale bounds in [Distribution](Distribution.md) and Characters. The reserved prime is excluded from $W$ and from all moving divisors. Every hit prime exceeds $M/\max c_i$.

Use $P$ as in [Price](../Price.md), $h=.00943V/(k\log k),Y_0=10^{-13}V$, with the actual new $k$, and $Q=(J_1/(wV))\sum_l Q_l$ as in [the second polynomial](../../g22/adversarial/shared.md#a-second-polynomial). Thus $Q_l$ replaces the $l$-th coordinate of $P$ by the constant weight one on $e^{Y_0}<m_l\le X^{.48}$, and the product cutoff $X^{.0095}$ applies to the other coordinates only. Squarefreeness and the exclusion of $W'$ apply to the whole row. For moments $[H]=\sum_n H(n)/(N_0 I^k)$ on that class. Write $C_g,C$ for group and total hit counts and $T=kJ_1^2/(wVI)$. Here $w=\varphi(W)/W$ is used for the external density, $w'=\varphi(W')/W'$ in the harmonic estimates. Do not replace $I^k$ by an approximation.

## Rechecking the moments

The directed bounds of [G35](../../g35/result.txt) give $36.7124<T<36.7501$ and $3929<\log k<3930$. In [Price](../Price.md) replace the logarithm bounds by
$\log k-18<\log(1+Y_0/h)<\log k-16$.
The mean length in the ordinary coordinates is below $.009433 V$, by integrating $t(1+t/h)^{-2}$ as in the harmonic estimate there. The variance sum is bounded by $1.01khY_0$. The tail probability with spare $.000066V$ is below $10^{-10}$. The small-prime overlap terms and independent matrix estimates used to obtain (15) remain below the same bounds. For one long coordinate use
$L=\sum_{m\le X^{.48},(m,W')=1}1/m$ with $|L/(wV)-.48|<10^{-12}$. Removing terms through $e^{Y_0}$ costs at most $2\cdot10^{-13}wV$. Even after marking, the long coordinate is outside the short product constraint. Its collision with any active coordinate has the same squared-prime reciprocal tail as before.

For clarity, in the reference table of [the second polynomial](../../g22/adversarial/shared.md), ordinary coordinates have to match, while each marked coordinate contributes its own harmonic sum per occurrence. Hence $PQ_l,Q_lQ_r$ for $l\ne r$ have zero reference without prime tests. At prime $i$, $PQ_l$ has zero reference for $l\ne i$. The other entries have enlarged references $L I^{k-1}$ for $Q_l^2$ and $J_1 L I^{k-1}$ at prime $i$ for $P Q_i$. For the zero entries the enlarged bounds after deleting error primes are $J_1 I^{k-1},J_1^2 I^{k-2},J_1^3 I^{k-2}$, respectively. The deletion argument drops the long lower cutoff only on the error terms. Its relative error compared with those enlarged references is at most $10^{-9}$, by the local $10(k+1)^2/p^2$ sum. After the scalar of $Q$, the prime density and normalization, the zero entries cost at most $10^{-9}T,10^{-9}T^2,10^{-9}T^2$ respectively after summation, with the usual $10^{-8}$ relative slack for the main entries.

The longest products for progression rounding have exponent $2(.0095+.48)=.979$, leaving total error below $X^{.98}$ by the divisor expansion of the same reference. The mixed prime modulus has moving part at most $X^{.499}$. At each full modulus the hit choices in one prime test and the divisor coefficient after extraction of $(1+V)^{2k}$ cost at most $\tau_2(Fq)^{J+2}$. Use (3) of [Characters](../Characters.md) with its divisor weights at both endpoints. The fixed and logarithmic factors including these extractions and the $k^2$ summations cost less than $E_{.005}$. Higher prime powers cost at most $X^{.499}(1+V)^{4k}$ times the number $O(\sqrt{10DX}\log(10DX))$ per label. Since $\log D$ and the logarithms of the other extra factors are below $V^{.005}$ this is negligible relative to the sample mass. At primes use the endpoint logarithm discrepancy below $10^{-10}$. In the signed mixed test one may use partial summation on the class means, or control the error of replacing the log weight by Cauchy on the unweighted mass $[P^2],[Q^2]$ with an additional factor $k\log(10D)/V$. Thus with $\epsilon=10^{-5}$,

```math
[P^2]\le1+\epsilon,\quad (1-\epsilon)T\le[P^2 C]\le(1+\epsilon)T,\quad
 [P Q]\le\epsilon T,\quad [Q^2]\le(.48+\epsilon)T+\epsilon T^2,\qquad
 [P Q C]\ge(.48-\epsilon)T-\epsilon T^2 .
```

## Signed pair and actual location

Use precisely [the signed comparison](../../g35/Prices.md) with the original bin choices. [Distribution](Distribution.md) proves the two required discrepancy replacements. The numerator on a reversed count is the **actual** unrestricted factorization count. For its integral use [the correction argument](../../g23/weighted/count.md#the-correction) with the prime-measure replacement supplied by Characters. At fixed other factors of product $H$, the absolute error is bounded by $10^{12}(1+V)^2 e^{-v^{.4}/10}x_+/H$ in place of the previously used power error, by partial summation on the prime interval above $X^{4/68}$. Summing the at most 17 factors, factorial weights and the stated profiles still costs less than $10^{-10}$ in the normalized density. The same estimate holds for its designated subset. Inclusion of repeated factors in the upper estimate for the correction has the right sign.

Here are the remaining sign and normalization checks.

* On a rough squarefree input $y$ the sum of marked coefficients including the empty subset plus its negative-part correction is nonnegative. At a prime it equals one. Both forms are evaluated on the same argument, and in the pair estimate the short polynomial is $P_E$ of [G23](../../g23/weighted/count.md). On two primes $P_E=P$. Outside this set neither sign of the direct term may be dropped. For repeated factors and higher prime powers keep the $X^{.98}, X^{.9}$ errors there.
* When the reserved prime is present, apply the direct sieve with roughness exempting it. Pay for any extra negative contribution by [G35's two-root square](../../g35/Classical.md#a-short-two-root-estimate-at-the-reserved-prime). The root of that prime is imposed only in the ordinary integer rounding calculation. The other two roots cost at most $10^{26}/p_*$ in normalized mass by conditional blank indicators, changing the probability to $2/(p-k+2)$, and the truncated Selberg square there. Even using $3\cdot2^{17}$ in absolute value for the marked coefficient, and $2$ for $\Lambda/V$, this costs less than $10^{-9}$. The reversed sieve is an upper bound and can omit this prime freely.
* On the other primes the short comparison of Price applies also to the **difference** of upper and lower short weights. Given a short hit, only blank indicators remain there. The change of local probabilities thus bounds the conditional cost of this nonnegative difference by $1.1\cdot10^{-6}$ times the avoided-root expectation and the avoidance product, using the [direct expectation bound](../Sieve.md) at $4\cdot10^6$. For a negative term the inequality $U_s L_l-(U_s-L_s)U_l\le I_s I_l$ follows from $0\le I_j\le U_j,\ L_j\le I_j$ for the two no-hit indicators. Indeed $U_s(I_l-L_l)+(U_s-L_s)(U_l-I_l)+(I_s-L_s)I_l\ge0$ is the difference. For clarity let $A,B$ be the short averages with $P_E^2$ against $U_s,U_s-L_s$, divided by the avoided-root expectation times the short avoidance product. Then $1\le A\le 1+B,\ 0\le B\le\delta=1.1\cdot10^{-6}$. The exact short no-hit weight gives 1 after this normalization. Writing $V_l$ for the long avoidance product and $f_l,F_l$ for its curves,

```math
(A\mathbb E L_l-B\mathbb E U_l)/V_l
   \ \ge\ f_l-10^{-8}-\delta(F_l+2\cdot10^{-8}).
```

  Indeed $A f_l\ge f_l$ since $f_l\ge0$ at the applicable parameters, and $A\le1+\delta$ bounds the error. This permits a negative long lower expectation near parameter 2. On the positive side the shortened endpoint is used if the long parameter is below two. This yields the two signed rates of [G23](../../g23/weighted/count.md#the-direct-side) within .00015 per absolute logarithmic volume, including the tiny change of wheel product. The volume is below 3 and the prime-measure replacements cost less than $10^{-8}$ as there.
* The fixed density of $\Lambda/V$ at one prime is $N_0/(wV)$, and the short partner price has the additional factor $1/(wV)$. The reverse transfer uses the same normalization. There are at most $2V$ auxiliary scales, fewer than $10^7$ direct subcells and 50271 negative profiles. All discrepancy and earlier power errors together are below $10^{-9}\mathcal M$ by [the transfer calculation](../../g23/weighted/count.md#transfer-at-the-fixed-and-variable-moduli), where $\mathcal M=N_0 I^k(T/k)^2$.

Use the [replayed directed totals](Finite.md). Keep .553 and .560 unchanged for this bound. The rate per ordered pair is at most

```math
3.261918+3.62(.0424)-.048(.03877)+.00047 = 3.41401504 <3.4141.
```

Consequently $[P^2\sum C_g^2]\le(1+\epsilon)T+3.4141T^2/11$. If there were no two occupied groups at distance 3 through 8 then every pair of occupied groups would have circular distance at most two. They fit in three consecutive groups, so $C^2\le3\sum C_g^2$. Expanding the nonnegative square $[(PC-TP-Q)^2]$ contradicts this by the [G35 margin calculation](../../g35/Theorem.md#3-comparison-at-the-very-same-score), with surplus above .00015. Thus there is a common argument with two hits at the required distance.

The shift difference lies between $2.9999S$ and $8.0001S$ and divides both cofactors. Division gives adjacent integers in the claimed range. As in Setup, reducing an exact sum modulo each prime after clearing its row forbids both positions. The reciprocal sum of every possible denominator above this pair is less than one since $2.997/8.0001>1/e$. Any exact list ending at the given maximum has an entry below and another above the pair. This completes the proof from the stated inputs. It changes neither historical endpoint. The two assigned G37 maxima are **below** the cutoff here.
