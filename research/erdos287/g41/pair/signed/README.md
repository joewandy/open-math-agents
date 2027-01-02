# What the short tests can miss

**The desired 1.078 ratio fails for a comparison law preserving the one-label data and passing the short centered prime tests.** The prime payment in that law still exceeds .1353 per hit. The pure parity example and its mixtures with the product comparison satisfy the weaker numerical bound 1.188. Section 4 gives a different perturbation that exceeds 1.1938. Neither calculation verifies the [four new mixed moments](../projection/README.md) for those models or the pair bound on the simultaneous integers.

## 1. The exact signed test

On the actual sample use $W(F,S)$ for the ordered sum over distinct labels in the same group, with first weight $F$ and second weight $S$. For any signed $S$ the [formal identity](../formal/PairProduct.lean) is
\[
 W_F=2W(F,S)-W_S+W_{F-S}.
\]
An estimate on short divisors can be useful for the first two terms. The last term is signed, with its diagonal removed. For a positive comparison weight $G$ wherever $F-S\ne0$, nonnegative elsewhere, an upper bound on the last term is $W((F-S)^2/G,G)$ by the arithmetic-geometric mean inequality and exchanging the two labels. Define $0/0$ as zero here.

[An exploratory search](pilot.py) fits $S$ on two sets of marks for a uniform medium-size grid using all 79,707 interior profiles and the prime. It grants ideal products of distinct-label masses and uses midpoint volumes from [ideal.py](../../price/ideal.py). With $E$ the profile mass having prime mass one, $f=E F$, the resulting price is
\[
 f^2+(E G) E[(F-S)^2/G]-(E(F-S))^2.
\]
Shifting $S$ by a multiple of $G$ does not change this expression. The least squares fit minimizes the middle term in the selected columns. When $G$ belongs to that span it also makes the last term zero. For a smaller span this only tests one candidate. We used five choices of $G$ and three positive offsets. The [lowest observed price](pilot.txt) was 8.828997 in units of $T^2/11$ before any distinct-label correction. These are floating diagnostics under a hypothetical rule. The actual upper estimate is [the separately checked one](../switch/README.md).

## 2. A shared parity sign

Use [Compatible §§1–4](../../bias/Compatible.md) with its paper assumptions, the exact weighted sample and the same splitting into good residue cells. Freeze the original argument, eligibility mask and all ineligible or bad-cell values. Inside each good eligible cell use its label measure $W_i$ with prime mass one, and $p'_i=1/W_i[1]$. The suppressed cell index is the same throughout the draw. The measure is supported on squarefree integers with every factor above $Y=X^{10^{-8}}$. In particular $p'_i<3.1\cdot10^{-8}$ by [Mask](../../bias/Mask.md) and Compatible (1).

Use the pure sign $D(u)=(-1)^{\Omega(u)+1}$ in place of the marked sign of [Comparison §2](../../bias/Comparison.md). For each eligible $q\le X^{.4875}$, including 1, [Fixed §§3–5](../../bias/Fixed.md) as localized in Compatible shows
\[
 |W_i[1_{q\mid u}D(u)]|\le10^{-45}/q,\qquad W_i\{u=q p,\ p\text{ prime}\}\ge.99/q .
\]
Indeed the residual log sum is at least .5125 and the signed density in Fixed §5 is just $\pm L(v)$, with its factorial bound. The residual weights here have no extra interval mark. Write $e_i(q)$ for the signed integral and $R_{i,q}$ for the conditional probability on $q p$. Set
\[
 L_i=D W_i-\sum_q R_{i,q}\sum_{q\mid r}\mu(r/q)e_i(r).
\]
The events used for $R_{i,q}$ are disjoint since the terminal prime exceeds $X^{.5125}$. Each divisor through $X^{.4875}$ on such an event must divide $q$. Divisor inversion gives zero $L_i$ mass on every short divisor test including 1. The correcting density is below $10^{-35}$ relative to $W_i$ by the reciprocal product bound in Comparison.

The first law draws from $p'_i W_i$ independently given the frozen data. For the second take one independent fair sign per group and, given these signs and the frozen data, draw independently from
\[
             p'_i(W_i\pm(1-10^{-8})L_i).
\]
These are probability laws by the zero constant moment and the density bound. Integrating out the signs preserves every marginal. Each product of divisibility indicators with per-label combined divisor through $X^{.4875}$ has the same expectation in the two laws, also with an arbitrary function on one additional label. This equality is between the two laws before repair. The assertion includes tested label sets whose aggregate modulus is larger. It does not identify the corresponding moments of the actual progression.

Each pair law is at most twice its product reference by the bound on the signed density after scaling. Thus Compatible §3 gives the centered prime estimate of [Short (1)](../../bias/Short.md), and the finite repair of Compatible §4 applies to both laws. It preserves the marginals, the mask, polynomial weight and frozen values, enforces no shared prime, and costs at most $X^{-.7\cdot10^{-8}}$ in total variation. With the pointwise bounds there the centered estimate survives and the ordinary moments below change by less than $10^{-100}$. The common small congruences persist. Exact differences at the same integer need not hold.

## 3. Size and direction of the effect

At a good eligible label in units of its prime mass write $u_i=W_i F_2$, $v_i=W_i F_3$. Fixed (3) in the cell uses the same image interval as the global estimate. The [lower](../../direct/checks/coupled.txt) and [upper](../../direct/checks/pair.py) integrals, allowing $10^{-8}$ per length, give
\[
 1.69520424\le u_i\le1.697021032,\qquad
 .74553577\le v_i\le.747010355.
\]
The conditional mean before the factor $p'_i$ is $u_i+v_i$ plus or minus $(1-10^{-8})(v_i-u_i)$ with error below $10^{-33}$. Consequently a same-group pair acquires the product of the two signed shifts, each negative with magnitude above .94819386. Equivalently the same-length terms almost double and the mixed terms nearly vanish. The upper bound uses
$(u_i+v_i)(u_j+v_j)+(v_i-u_i)(v_j-u_j)=2(u_i u_j+v_i v_j)$,
allowing separately for the tiny correction. The reduction factor on the second product only decreases it.

Average over the groups with $\mathcal E=\langle\sum_g \cdot\rangle/11$, let $t=H/11\in[3.187,3.194]$ and $\lambda_g=\sum_{i\in g}p_i B_i$ with the original eligibility probabilities as in Mask. Cauchy and Mask (1) give $t^2/m\le\mathcal E\lambda^2\le1.00003 t^2$. Deleting the diagonal costs at most $3.1\cdot10^{-8}t$. The change to cell probabilities on good cells costs at most $2k^2m e^{-.064V^{.1}}$. The exceptional mass is below $e^{-.114 V^{.1}}$ and even $64k^2$ bounds the products of the group scores. Thus for distinct pairs the weight $\mathcal E\sum_{i\ne j}p'_iB_i p'_jB_j/t^2$ restricted to good entries lies in
\[
 [1/1.00001-3.1\cdot10^{-8}/3.187-10^{-8},\ 1.00003+10^{-8}].
\]
Multiplying by the preceding pair bounds gives $11W_F/H^2$. Divide by $(M_F/H)^2$ with the actual, unchanged marginal. The [rational computation](contrast.txt) yields the following outward bounds.

| Model | $11W_F/M_F^2$ lower | Upper |
|---|---:|---:|
| Product | .997298 | 1.002729 |
| Shared parity | 1.147812 | 1.154234 |

For either comparison $J/H\le1+2(1.00003+10^{-8})t+10^{-8}<7.389$ by pair domination, hence $O/H\ge H/J>.1353$. The 1.078 estimate is stronger than needed for this example. Mixtures interpolate the pair ratio linearly because the marginal is exact. The 40 and 60 percent shared-sign cases were reserved as additional checks of the finite [RW classification](../rw/held.rw). No boundary for all mixtures is inferred.

    bash g41/wide.sh - <g41/pair/signed/contrast.py | cmp - g41/pair/signed/contrast.txt
    bash g41/wide.sh - <g41/pair/signed/pilot.py | cmp - g41/pair/signed/pilot.txt


## 4. A stronger test of the new threshold

**There is also a comparison above 1.1938.** In §2 replace the parity sign by
\[
 D_*(u)=(-1)^{\Omega(u)+1} \frac{\sum_b c_b \prod_{i=4}^{32}{a_i(u)\choose b_i}}{10000014},
\]
where $a_i$ counts prime factors in $(i/65,(i+1)/65]$ in log size. A key in [the integer table](envelope.json) lists the bin indices with multiplicity $b_i$. Its empty entry is 10000000. This is a perturbation of the comparison draws. The score $F$ under study still uses exactly the original 150 marks.

[The checker](envelope.py) enumerates every sorted list of visible bins with index sum at most 65, including the empty list. Every eligible integer has such a list since its total size is at most $1+10^{-30}$. The integer numerator has absolute value at most 10000014 on all 166,462 lists. This proves $|D_*|\le1$ including integers with many invisible factors.

To verify cancellation, apply Fixed (3) within the good cell for the original divisor $q$ alone. Use the 29 bins and the two outer intervals. At a fixed $q$, the new rule is a symmetric bounded function of the residual bins, with known contributions from $q$. Set it to zero for impossible bin counts with lower index sum above 65. In the continuous integral expand a mark by choosing its factors either from $q$ or from residual slots. For $h$ residual factors and $b'_i$ selected at each bin, the choices in the integral divided by $h!$ leave the reciprocal factorial for the unselected slots times $\prod_i1/b'_i!$. The case of no remaining slots is impossible since
\[
 \xi-\log_X q-\sum_{\rm selected} x_p
 \ge 1-.4875-33/65>.0048 .
\]
The $33/65$ bound is checked separately for every nonzero key by summing its upper endpoints. All residual lengths needed still fit the original cutoff of 100000100 since the unselected sum is at most $1+10^{-30}$ and at most six slots are selected. Thus the alternating sum over the unselected slots is the Dickman expression of Fixed §5, of absolute value below $210/1001!$. The selected integrals are at most one per bin occurrence since $\log((i+1)/i)<1$. There are at most $2^{16}$ choices from $q$ per key, 156 keys and normalized coefficients at most two. The bound $10^{-45}/q$ survives including transfer. This argument never applies the distribution theorem to a modulus formed from $q$ times all the extra marks.

Consequently the same correction, cell argument and repair work. The signed shift at $F$ is now computed directly with the table. At log total one, on each two- or three-slot cell the table and score are constant. Use the barycenter lower and vertex upper means from Coupled, taking the endpoint according to the sign of $-D_*F$. The cost of changing the total by $10^{-30}$ is below $10^{-18}$ by the strip argument in [the mixed moment estimate](../projection/README.md), with both step functions constant on the original bins. Include the error in Fixed (3), the scaling $1-10^{-8}$ and the correction density. The signed shift is negative with magnitude greater than 1.08342912. [The resulting rational bounds](envelope.txt) are
\[
        11W_F/T^2>7.13081,\qquad 11W_F/M_F^2>1.19380 .
\]
The pair domination argument of §3 still gives $O/H>.1353$. Thus the short centered tests with the stated mask and marginals do not force even the new pair bound. We have no example violating either bound on simultaneous values of the forms.

[The floating search](search.py) proposes coefficients using the prime and one- or two-slot marks. It alternates a linear program on selected profiles with checking every profile for violations. Two larger searches allowing three or more slots were stopped after the smaller table passed the exact check. None of the floating optimization values is used as a bound.

    bash g41/wide.sh - <g41/pair/signed/search.py | cmp - g41/pair/signed/envelope.json
    bash g41/wide.sh - <g41/pair/signed/envelope.py | cmp - g41/pair/signed/envelope.txt
