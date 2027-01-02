# Switching the two complete composite labels

**On the paper distribution estimates used below, the ordered within-group sum for $F=F_{23}$ is bounded by $11W_F/T^2<9.345704$, or $11W_F/M_F^2<1.568850$.** This improves a first bound of 12.088130 in $T$ units from switching on the least factor. The [desired comparison](../../direct/Pairs.md) of 1.078 remains open. A loss specific to the arithmetic–geometric mean (AM–GM) argument is large enough to matter even with ideal multiplication of marginals.

Use the [original sample, marks and reserved prime](../../direct/Coupled.md), with brackets including the original short weight $P(n)^2$, $H$ the total weighted prime hits, $T=kd$ the predicted total and $m=\langle1\rangle$. Write $F_r$ for the part of $F$ with $r$ prime factors. Thus $F=F_2+F_3$. For $r,s\in\{2,3\}$ define
\[
 C_{rs}=\frac{11}{T^2}\left\langle
 \sum_{i\ne j,\ g_i=g_j} F_r(T_i) F_s(T_j)\right\rangle .
\]
Both orders occur in the total $C=C_{22}+2C_{23}+C_{33}$. A uniform bound of $B d^2$ for a single ordered distinct pair implies a bound of $(1-11/k)B$ for the corresponding sum in these units. The estimates in the table are rounded upward from [the arithmetic record](checked.txt).

| Estimate | $C_{22}$ | $C_{23}$, one direction | $C_{33}$ | $C$ priced jointly |
|---|---:|---:|---:|---:|
| Minimum over two directions on each pair of cells | 8.098411 | 3.830585 | 3.685849 | 12.088130 |
| Short polynomials with pointwise comparison | 6.812288 | 3.160635 | 2.357375 | 9.345704 |

The joint column uses one estimate for the combined score. Summing the separate columns would charge some of the same allowances more than once.

## 1. Arithmetic estimate used in either direction

For fixed distinct labels $i,j$ retain a bounded nonnegative function $D_i$ of the full factorization of $T_i$, supported on squarefree products of two or three primes exceeding $X^{4/65}$. The profiles use the 65-bin grid of Coupled, with a single extra cut at .474 only in §4 below. Let $R(D)$ be an upper bound for its **unrestricted** simplex integral at every total log size $\xi\in[1,1+10^{-30}]$, including the ordering factorial and the reciprocal log sizes, before imposing the progression. The bounds below use $D_i\le 10^6$. At $j$ use a short expression $G_j$ consisting of survival through $X^{a/65}$, $4\le a\le9$, ignoring the possible reservation, times a signed linear combination of binomial marks. For each mark $q$, the bins $b$ in $q$ satisfy $b\ge a$, and $\sum_{b\in q}(b+1)+a\le .474\cdot65$. Denote the calculated upper cost by $U(G)$. The estimate is
\[
       \langle D_i G_j\rangle
       \le d^2\big[(R(D)+10^{-12}) U(G)+10^{-12}\big].             \tag{1}
\]
All the $U(G)$ used here are positive. The same estimate holds if $G_j$ is set to zero on nonsquarefree values and values divisible by the possible reserved prime, by the error argument below. We use the following paper inputs, which require independent review and formalization.

* Use [Short (2)](../../bias/Short.md) and [the product argument](../../alternate/correlation/LargeFour.md) §§3–5 with $D_i$ in place of the four-prime count. All prime slots exceed $X^{4/65}$. There are fewer than $65^3+65^2$ ordered bin patterns and the bin boundaries are single-coordinate restrictions. Splitting boxes at the extra cut for §4 adds fewer than $10^6$ patterns. Retaining repeats in an upper count or deleting them for signed terms costs negligibly. For the latter, in each reduced class modulo $v$ the number of integers up to $x$ with such a repeated prime is at most $x/[v(X^{4/65}-1)]+\sqrt x$ by summing the single-class square test over primes coprime to $v$. This still has a power saving summed through $X^{.4993}$ before divisor-weight Cauchy. Replacing each slot by the prime integral over the full transformed interval costs less than $10^{-30}$ in the density, as in LargeFour §4. All fixed profile counts and weights fit this allowance.
* The mark and sieve divisors on $j$ are tested **at the same argument** as $D_i$. For instance $u\mid T_j$ selects $T_i\equiv(h_i-h_j)\overline{c_i}\pmod u$ by the exact difference of the two forms. Incompatible roots give no points. After including the ordinary short rows, each compatible assignment specifies a unit class on the full product at $i$. These are precisely the moduli in [Coupled §3](../../direct/Coupled.md), with
  \[
  .025+.00008197+.474+.00001<.4993.
  \]
  No moving modulus uses the reserved prime. All marked primes exceed the short row primes. The maximum number of marks increases to five, with at most 216 keys. Thus the absolute coefficient bound in [Survival §3](../../bias/Survival.md), multiplied by $216\cdot5!\cdot2$, fits the divisor weight $\tau^{16k}$ of Short. The resulting normalized discrepancy is below $\exp(-.1V^{.1})$ even with the profile counts and weights. Full prime products are never replaced by independent draws.
* Recombination of the $1/\varphi$ factors gives exactly the same relative one-root sieve bounds as in Coupled §3. In particular the full count divided by $|J_i|/V$ replaces the corresponding unrestricted prime count, which was one up to the endpoint error. Apply the upper sieve for positive coefficients and the lower sieve for negative ones. For the cutoff $a/65$, the reciprocal product constant lies between the endpoints $11.790649154902\cdot65/(21a)$ and $11.790649154907\cdot65/(21a)$ by the same prime reciprocal calculation. In [the verifier](verify.py) the factors of a mark run over $512$ subintervals per bin. Their logarithmic masses are convolved with upward rounding, and the error at total upper log size $v$ uses index $\lfloor640(.474-v)65/a\rfloor$ in the one-root table. For the coarser cells of §2 only a single mark or the empty key is used. Every index is at least 640. The code checks relative errors below three and absolute main volumes below 100. The short row relative error below $10^{-8}$ and the remaining normalization, sieve, collision and endpoint changes fit the addition of $2\cdot10^{-7}$ times the absolute volume plus $10^{-8}$ to $U(G)$, exactly as in Coupled. The change in slot count does not enter the one-root recursion.
* For the optional zeroing correction, $|G_j|\le 2\cdot2^{16}$ since all distinct counted factors exceed $X^{4/65}$, and the absolute coefficient of each subset is at most two. On surviving values with no reserved divisor any repeated prime exceeds $X^{4/65}$. Its contribution is negligible by the pointwise bound $P^2\le X^{10^{-40}}$ and the single-label square count in [Fixed §2](../../bias/Fixed.md). At a reserved hit on $j$ bound the anchor by $10^6$ times the indicator of survival on $i$ through $X^{10^{-8}}$. The [ordinary reserved-root bound](../../bias/Crossing.md) is at most $2Ld/p_*$ in brackets, $L<2\cdot10^8$ there. Indeed the additional root has probability $1/p_*$ in the residue main term and consumes exponent below $10^{-12}$. As $p_*>k^2$ and $d>35/k$, these changes together cost below $10^{-100}d^2$, well within (1). No prime distribution assertion at a modulus containing $p_*$ is used.

## 2. Cell minima

For each label separate the least log size into the five bins $a=4,\ldots,8$ and a last cell $a=9$ for every least size above $9/65$. The $a$th bin is $(a/65,(a+1)/65]$. On the first five cells use the survival cutoff $a/65$ and count every distinct prime divisor in that bin, with coefficient equal to one plus the original singleton coefficient at $a$. Such a prime is present in the target cell. Checking all the two- and three-factor profiles gives $F$ at most this coefficient throughout the cell. On the final cell use just survival through $9/65$ since $F\le1$. Each expression is globally nonnegative. It can overcount outside the corresponding exact cell.

Write $M_a$ for the full integral ceiling of $F$ restricted to a cell, padded by $10^{-12}$, and $U_a$ for its short cost. Apply (1) to either label. For a pair of cells the same nonnegative contribution is bounded in units of $d^2$ by
\[
                   \min(M_a U_b, U_a M_b)+10^{-12}.
\]
Take the minimum **before** summing the 36 disjoint target cells, as in [Paired §4](../../alternate/correlation/Paired.md). The allowance $10^{-9}$ in the verifier absorbs the sum of the additive errors. For a single length on one side, replace its $M_a$ by the restricted integral there. The target cells differ from the overlapping majorants, whose intersections are never subtracted.

## 3. A sharper estimate by two applications of (1)

Each of the four rows in [polynomials.txt](polynomials.txt) is a dictionary of binomial mark coefficients in units of $10^{-10}$. Add $10^{-6}$ to the empty coefficient after rescaling, use the common survival cutoff $4/65$, and set the result to zero at nonsquarefree values or a reserved hit. The resulting functions are $G,G_2,G_3,B_2$ in that order. The three $G$ scores need only be positive on the corresponding target support and nonnegative elsewhere. The last score must satisfy $B_2\ge F_2$.

For each sorted multiset of bins $x=(x_1,\ldots,x_r)$ let $j'=65-\sum x_i$. Enumerate $0\le j'<r$ for $2\le r\le16$. This includes the thin upward endpoint strips. In the actual sample $T_i>X$, so the zero-volume endpoint $j'=r$ cannot occur. For each length and deficit the code checks the total number of ordered compositions. It evaluates the four polynomials using all multiplicities in 101,287 profiles. The smallest values there in units of $10^{-10}$ are 9991, 9993, 8104 and 9985 respectively. On primes the value is the positive empty coefficient, and on the omitted inputs all scores are zero. The verifier checks $B_2\ge F_2$ and positivity on all required profiles. For the full integral costs it uses the vertex bound of Coupled §4 with the actual per-profile charge, including the factor $65\cdot10^{-30}$ for the change of slice volume.

Define $D=F^2/G$ where $F>0$ and zero elsewhere. Then $D<10^6$ on its entire support by the same check. For every pair of labels the arithmetic–geometric mean inequality gives
\[
             2F_i F_j \le D_i G_j+G_i D_j.
\]
Both orientations on the right use the full factorization at one label. Summing over ordered distinct pairs, the two terms have the same sum. In units of $T^2/11$ the resulting upper estimate is $U(G)(R(D)+10^{-9})+10^{-9}$. For $C_{22},C_{33}$ replace $(F,G)$ by $(F_r,G_r)$. For $C_{23}$ use $F_3$ on the full side and $B_2$ on the sieved side. The arithmetic bounds, rounded upwards, are

| Case | Complete integral ceiling | Short cost |
|---|---:|---:|
| Joint | 2.122851 | 4.402431 |
| 22 | 1.574845 | 4.325690 |
| 33 | .349935 | 6.736612 |
| 23 | .747011 | 4.231045 |

Use the full precision in [checked.txt](checked.txt) for the final bounds. For the relative comparison use $M_F/T\ge 2.44073\cdot.99999$. The shorter columns come from separate pointwise inequalities. In particular the 23 bound does not require the mixed term to factor.

## 4. A limitation from balanced semiprimes

Here is a limitation on one specific class of estimates. Imagine being able to price each AM–GM term at the product of its individual weighted marginals divided by $m$. This is a hypothetical pricing rule. It does not describe the true arithmetic pair sum. Even this price is **above 7.1588 in $T$ units** when the partner polynomial depends only on divisibility through $X^{.474}$. The same limitation applies to the joint choice in §3. It need not apply to the disjoint-cell procedure of §2 or to signed corrections.

Write $H_i=\langle I_i\rangle$, $M_i=\langle F_i\rangle$. Take $v=.474$. A prime and a squarefree semiprime with both factors exceeding $X^v$ give identical divisibility indicators at every divisor through that level. Both semiprime factors lie outside the visible bins and $F=1$ there. In units per $H_i$ the mass of these semiprimes is within $10^{-10}$ of
\[
 \mu(v)=\int_v^{1/2}\frac{du}{u(1-u)}=\log((1-v)/v).
\]
Indeed [Fixed (3)](../../bias/Fixed.md) at $q=1$ applies to these two slots. At total $\xi$ the integral is $\xi^{-1}\log((\xi-v)/v)$, with $1\le\xi\le1+10^{-30}$. The denominator of Fixed (3) is the average of $1/\xi$ over the same interval. The same argument works at $v=.4$ and $v=17/65$. For the actual contribution restricted to **both** labels of this semiprime kind at $v=.474$, one can use the full count and a [partner square](../../credit/Square.md) on the other side. The partner avoids all primes through $X^{.237}$ there. The 4.22 cost of the square uses the same unit-class transfer as in [Switch §3](../../bias/Switch.md), so this restricted pair, including the same $10^{-8}$ integral allowance as in Coupled §4, costs below .44 in $T$ units. This last bound overlaps the earlier estimates and is not added to them.

For the limitation, let $\mu_i$ denote the actual hidden mass per $H_i$ and $G_i$ be any nonnegative short function positive where $F_i>0$ and **constant across the primes and hidden semiprimes** at label $i$. Its value there is positive. Set $D_i=F_i^2/G_i$ with the same convention as above. On this part the square root of the product of the two marginal integrals of $D_i,G_i$ is $H_i\sqrt{\mu_i(1+\mu_i)}$. On the rest it is at least $M_i-\mu_i H_i$ by Cauchy. Applying two-term Cauchy to the sum of the two parts,
\[
 \sqrt{\langle D_i\rangle\langle G_i\rangle}
 \ge M_i+\delta H_i,\qquad
 \delta\le \sqrt{\mu_i(1+\mu_i)}-\mu_i .
\]
The last function increases with $\mu_i$. The code bounds it below by using the positive odd series for $\log((1-v)/v)$ at $1-2v$, its geometric tail, and a downward integer square root. For $.474$ the result exceeds .234918.

The product price for each unordered pair is at least $2(M_i+\delta H_i)(M_j+\delta H_j)/m$, even allowing reciprocal rescalings in the two orientations. Thus the ordered product price has lower bound
\[
 \frac{(M_F+\delta H)^2/11-\sum_i(M_i+\delta H_i)^2}{m}.
\]
The term subtracted here is only for the missing diagonal. By [Mask (7)](../../bias/Mask.md) and the common one-blank row comparison, $H_i\le 2H/k$. By [the same one-label estimates](../../direct/Pairs.md), $2.44073H_i\le M_i\le2.444032H_i$. With $\delta<1/2$ the diagonal is below $10^{-100}\min(H^2,M_F^2)/11$. Use $m\le1.00001$ and $H/T\ge.99999$. The resulting lower bounds on this product price are

| Unseen above | $T^2/11$ units | $M_F^2/11$ units |
|---|---:|---:|
| .474 | 7.1588 | 1.2014 |
| .4, as in §3 | 7.7847 | 1.3063 |
| $17/65$, as for the original 150 marks | 8.1632 | 1.3698 |

Only the shared value on prime and hidden semiprime inputs is used for this limitation. The optional zeroing on bad inputs in (1) does not distinguish these two classes either. This argument gives **no lower bound on the true $W_F$**.

## Verification

From the extracted research directory use the pinned, offline non-root worker.

    bash g41/wide.sh - <g41/pair/switch/verify.py | cmp - g41/pair/switch/checked.txt

The optional [floating search](fit.py) fits a nonnegative short polynomial with normalized price. It uses tangent lines to the reciprocal at successive profile values and adds missing positivity constraints. For the mixed bound it fits a semiprime majorant. Its cuts and floating costs have no authority in the rational verification. To regenerate the suggested data run

    bash g41/wide.sh - <g41/pair/switch/fit.py | cmp - g41/pair/switch/polynomials.txt

The numerical certificate checks the fixed data and arithmetic. The distribution inputs, inequalities on the progression, and the scope of the obstruction need mathematical review and formal proofs.
