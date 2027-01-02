# A signed bound on the common progression

**Under the analytic estimates listed below, the second moment of within-group prime counts per weighted hit is at most 14.17254.** The earlier [square estimate](../credit/Square.md) gives 14.475. The projection test would need a bound strictly below 11.851648. The new estimate retains a nonnegative term from actual composites. This provides [tests with only two and three prime factors in the remaining sum](Pairs.md).

## 1. What is counted

Use precisely [the G41 sample](../Theorem.md) with [one common reservation](../alternate/reserve/Removal.md). At each maximum $M\ge 2^{2^{10000\cdot4083k^2}}$, $k=11\cdot2^{4079}$, choose the exceptional prime, if needed, before constructing the shifts. All $k$ labels use $c_i T_i(n)=D_{\rm slope}n+u+h_i$ at the **same** $n$. Write
\[
 \langle f\rangle=\sum_n P(n)^2f(n)/(N_0 I^k),\quad
 m=\langle1\rangle,\quad C_g=\sum_{i:g_i=g}I_i,\quad I_i=1_{T_i(n)\ \mathrm{prime}},
\quad H=\langle\sum_g C_g\rangle,\quad J=\langle\sum_g C_g^2\rangle .
\]
Here $J$ is a count moment, $J_1$ is the harmonic sum, $V=\log X$, $\rho=\varphi(W)/W$, $d=J_1^2/(\rho VI)$ and $T=kd$. Use the short weight and harmonic estimates, the filtered prime and full single-product estimates of [Removal §§1–4](../alternate/reserve/Removal.md), [Short (2)](../bias/Short.md), [Fixed (3)](../bias/Fixed.md) and the sieve bounds of [Survival](../bias/Survival.md). These are paper inputs requiring review and formalization. We use $m\le1.00001$, $.99999T\le H\le1.00001T$ and $35.0834257<T<35.0834264$. [The projection note](projection/README.md) checks the additional moments from the same single-prime input. No spectral estimate or generalized Riemann hypothesis is used here.

For a function of one label define
\[
 M_F=\left\langle\sum_j F(T_j)\right\rangle,\qquad
 \operatorname{off}(F)=\left\langle\sum_j (C_{g_j}-I_j) F(T_j)\right\rangle .
\]
The latter counts ordered distinct labels in the same group. Take any signed $A$ equal to one on primes, put $N=(-A)_+$ and let $0\le F\le A_+$ vanish on primes. Pointwise $1_{\rm prime}+F\le A+N$. Thus
\[
 J+\operatorname{off}(F)\le H+\operatorname{off}(A)+\operatorname{off}(N).       \tag{1}
\]
[Lean](formal/SignedTest.lean) verifies this inequality. It reassembles the full prime count before estimating it. The original switched expansion is treated in §5. The two signed scores differ.

## 2. A fixed divisor score

Put $z=X^{4/65}$, $y=X^{10^{-8}}$. Require no prime divisor through $z$, ignoring the possible reserved prime $p_*$. If this fails set $A=0$. Otherwise count **distinct** prime divisors in each bin $i/65<\log_X p\le(i+1)/65$, $4\le i\le16$, by $a_i$. Use
\[
 A=\sum_q c_q\prod_i {a_i\choose b_i(q)}
\]
where $q$ ranges over the 150 keys of [marks.json](checks/marks.json), $b_i$ counts copies of $i$, and $c_q$ is the stored integer divided by $10^8$. The empty key has coefficient one. The [checker](checks/coupled.py) verifies $|c_q|\le1$ and $\sum_{i\in q}(i+1)\le26$. There are at most 16 distinct prime factors above $z$, hence $|A|\le2^{16}$. Every prime in the sample has $A=1$. Extend by $A=1,F=0$ on primes outside the sample if necessary.

On squarefree composites with **all** prime divisors above $z$, use $F=A_+$ for lengths two and three only ($F_{23}$), or for every length two through sixteen ($F_{\rm all}$). Set $F=0$ elsewhere. In particular these functions exclude divisibility by $p_*<X^{10^{-12}}$ when present.

## 3. The signed term with a prime fixed

For any distinct anchor and partner $i,j$, the desired upper bound is
\[
 \langle I_i A(T_j)\rangle \le 3.95103\,d^2 .                                  \tag{2}
\]
Follow [Proxy §§2–4](../bias/Proxy.md) with a different grid and budget. Expand the marks into distinct selected primes on label $j$. Count ordered choices and divide by $\prod b_i(q)!$. Each prime selected above $z$ costs $1/(p-1)$ in the reduced classes of $T_i$. Indeed the two roots are distinct there. At a compatible set of marked and short primes the shifted relation gives one unit class for $T_i$ modulo $(D_{\rm slope}/c_i)W$ times the moving modulus. Every modulus avoids the reservation.

Through $y$ use the block polynomials of [Survival §3](../bias/Survival.md) with the root at $i$ removed. Through $z$ above $y$ apply the one-root upper recursion on positive coefficients and the lower recursion on negative ones. Take $K=512$ cells per bin. For a mark with selected cells $(v/(65K),(v+1)/(65K)]$ in log size, put $a=\sum(v+1)$ over its slots. Give the recursion the exponent $.474-a/(65K)$, so $s=(.474\cdot65-a/K)/4\ge1$. This uses the actual cell endpoints even for repeated bins. The combined exponent including both short rows, the small blocks, the marks, the remaining sieve and the fixed progression is at most
\[
 .025+.00008197+.474+.00001=.49909197<.4993 .
\]
This requires the full range of Short (2). The slightly smaller exponent used in the example in Survival would not cover this choice.

The recursion proof of Survival (1)–(3) only uses the remaining exponent through $s$ and $v\le10^8$ in the error sum. Its grid padding is still sufficient for 640 steps per unit since the prime interval error is at most $100/\log y$ and the indices before the geometric tail are at most 64000. The [table code](../bias/checks/pivot.py) checks both supersolution inequalities and the tail condition after 55 iterations. The sign choices are pointwise inequalities before any actual counts are replaced. In expanding moduli, each large prime's role as sieve or mark is decided by its size. An ordered mark has at most $4!$ permutations. The block and short coefficient bound of Survival §3 multiplied by $4!\cdot150$ suffices, since each selected prime has a unique cell. The weight $\tau^{16k}$ in Short (2) absorbs $(10^9 k)^{\omega}$, and the remaining scale factors after division by $N_0 I^k$ leave error below $\exp(-.1V^{.1})$. This uses the same bounds on $D_{\rm slope},W,V$ as [the projection calculation](projection/README.md).

The main coefficient before the mark factors is
\[
 \frac{A_2}{I^k\rho V}\frac{\mathcal M(z)}{\rho}
       = d^2\Lambda(1+\epsilon),\qquad \Lambda=V\mathcal M(z).
\]
Here $A_2$ is the short square conditional on absence of both roots, with relative error below $10^{-8}$ from its harmonic value, and $\mathcal M$ is the reciprocal prime product in [Mask](../bias/Mask.md). The first factor comes from the unrestricted prime count on the entire image interval. The second comes from survival in the reduced classes. Endpoint, reserved-root and small-block errors together are below $10^{-80}$ in relative units before the bounded sieve errors. By [Survival §4](../bias/Survival.md) and the reciprocal-prime estimate between $X^{1/21}$ and $X^{4/65}$,
\[
 11.790649154902\cdot65/84 < \Lambda < 11.790649154907\cdot65/84 .
\]
For each cell the sum of $1/(p-1)$ differs from $\log((v+1)/v)$ by less than $10^{-100}$. Excluding equal selected primes costs a square tail at most $2/(z-1)$ per pair of slots times the unrestricted sums for the other slots. The aggregate of these changes is below $10^{-60}$ even allowing $150\cdot512^4$ ordered cell choices and both signs. Only the auxiliary residue calculation factors over primes.

The unperturbed cost for a key is $\Lambda c_q\prod_i\log((i+1)/i)^{b_i(q)}/b_i(q)!$. To this add the absolute costs integrated against the corresponding relative error at $\lfloor640s\rfloor$. The checker encloses each log by the odd series at $1/(2v+1)$ through degree nine and its geometric remainder. It convolves the upper cell masses, rounding up in units of $10^{-24}$. Packing into base $2^{192}$ is exact because the total of each input is at most $10^{24}$ and the digit product sums fit. The [output](checks/coupled.txt) bounds the absolute sum by 22, the signed main term by 3.625637796248 and the error by .325387223689. All individual relative errors are below three. Allow $2\cdot10^{-7}\cdot22+10^{-8}$ for the short square, normalization, collision and transfer errors together. The sum is below 3.95103.

## 4. Switching for the negative part and counting composites

Restrict $N$ to squarefree products with all factors above $z$, obtaining $N'$. They have between two and sixteen slots. We compute an upper integral $\nu$ for $N'$ and lower integrals for $F_{23},F_{\rm all}$. Use [Fixed (2)](../bias/Fixed.md) at total $\xi=\log_X T_j\in[1,1+10^{-30}]$. Write $x_a=(i_a+u_a)/65$, $0<u_a\le1$, $i_a\ge4$, and put
\[
 j'=65-\sum i_a,\quad \Delta=65(\xi-1),\quad B=\prod_i a_i! .
\]
One sorted bin tuple per multiset has multiplicity $r!/B$ at length $r$. Only $0\le j'<r$ matters since $j'=r$ has zero volume. Include $j'=0$ for the upward shift. With $\sum u_a=j'+\Delta$ the density after cancelling $r!$ is $65/(B\prod_a(i_a+u_a))$ in the first $r-1$ coordinates.

At $\Delta=0$ the slice volume is
\[
 v_r(j')=\frac1{(r-1)!}\sum_{l=0}^{j'}(-1)^l{r\choose l}(j'-l)^{r-1}.
\]
This follows by inclusion-exclusion for the cube and differentiation. It changes by at most $\Delta$ since the derivative of this convolution of unit-interval indicators is the difference of two translates of a function valued in $[0,1]$, almost everywhere. The reciprocal product is convex by log convexity. Jensen at the symmetric barycenter $(j'+\Delta)/r$ gives the lower mean. For the upper mean first scale all coordinates down by $j'/(j'+\Delta)$, using zero when $j'=0$. This preserves symmetry and increases the integrand. On the integer slice every point is a convex combination of zero-one vectors with $j'$ ones. Two fractional coordinates allow a perturbation in both directions, and a single fractional coordinate is impossible. Averaging over coordinate permutations gives the uniform vertex upper bound
\[
 \frac{[t^{j'}]\prod_a(i_a+1+i_a t)}
      {{r\choose j'}\prod_a i_a(i_a+1)} .
\]
Multiply by $65/B$ and the appropriate slice volume. The [integer check](checks/coupled.py) covers 79,707 interior and 21,580 boundary profiles. For each length and slice the sum of multiplicities equals the number of ordered compositions after subtracting four from every bin. Binomial marks count every choice of divisors in repeated bins. The integral bounds are
\[
 \nu\le .042422055552,\qquad
 G_{F_{23}}\ge 2.440740041530,\qquad
 G_{F_{\rm all}}\ge 2.666195550630 .
\]
For either $F$, [Fixed (3)](../bias/Fixed.md) at $q=1$ gives the single-label total. Use zero when any slot is at most $4/65$, group all bins above index 16 into one interval and divide the function by $2^{16}$. The denominator is the actual prime mass of that label, and $\overline{1/\xi}$ differs from one by at most $10^{-30}$. After summing, $M_{F_{23}}\ge2.44073 H$, $M_{F_{\rm all}}\ge2.66619 H$. The same transfer for $F^2$ permits scaling by $2^{32}$.

For the negative term use [Switch §3](../bias/Switch.md) in reverse. Keep the full product at $j$. Erase both short coordinates and use the square of [Square](../credit/Square.md) at $i$. Pointwise
\[
 P^2 I_i N'(T_j)\le P_{ij}^2 Z_i^2 N'(T_j)/S^2 .
\]
The square agrees with one after normalization on the prime event. Each tested modulus has moving exponent at most $.025+2(.237)=.499$. The full product at $j$ is in one reduced class. Its weight is constant on the bins just integrated. Use the full-length product discrepancy of [OneLargeCount §2](../alternate/correlation/OneLargeCount.md) as in Short (2), splitting at the fixed bin boundaries and allowing all lengths 2 through 16. Both parts have size at least $X^{4/65}$. The factors $16\cdot64^{16}\cdot2^{16}$ for lengths, bins and weight are absorbed by $\exp(.01V^{.1})$. The divisor assignments for the two short rows and square rows fit within $(1+V)^{2k+2}(16k)^{\omega(q)}$ and the same divisor moment as in Switch. The unrestricted full-product integral and unchanged Gram estimate $(1+10^{-7})/.237<4.22$ give at most $4.22(\nu+10^{-8})d^2$ per ordered pair.

There are two exceptions in passing to $N$. For repeats of primes above $z$, use [Removal §4](../alternate/reserve/Removal.md) with count at most $2N_0/(z-1)+X^{.51}$ and $P^2\le X^{10^{-40}}$, even after summing over $k^2$ pairs and charging $2^{16}$. A reserved divisor affects at most one label since its roots are distinct. Its union has mass at most $2k/p_*$ by [Crossing](../bias/Crossing.md). Cauchy gives total exceptional cost at most $2^{16}\sqrt{(2k/p_*)14.475H}$ by Square, negligible since $p_*>k^2$. No reservation means zero cost. Thus
\[
 \operatorname{off}(N)\le (4.22\nu+10^{-6})T^2/11 < .179023T^2/11 .               \tag{3}
\]
Counting at most $k^2/11$ ordered partners in (2) and using (1) gives
\[
 J+\operatorname{off}(F)\le H+4.130053 T^2/11\le 14.17254 H .                 \tag{4}
\]

## 5. Exact occupancy and the earlier switch

Write $O=\langle\sum_g1_{C_g>0}\rangle$ and $D_l=\langle\sum_{g:C_g>0}(C_g-l)(C_g-l-1)\rangle$. Integer counts imply $D_l\ge0$ and $l(l+1)O=(2l+1)H-J+D_l$. Using $l=14$ gives $O/H\ge.0706069$. Using $l=11$, $O>3m$ follows from $\operatorname{off}(F)+D_{11}\ge.772 T^2/11$. With projection, $\operatorname{off}(F)\ge.728 T^2/11$ suffices. Under failed separation, dispersion and the projection loss can help, as in [the precise identity](projection/README.md). Do not subtract $D_{11}$ again there.

For comparison, denote the original nonnegative score of [Switch §6](../bias/Switch.md) by $F^0$, its remainder by $R$, and its composite contribution by $S^0=\langle\sum_g C_g(\sum_{j:g_j=g} F^0(T_j)-C_g)\rangle$. Use $\operatorname{mix}(f)=\operatorname{off}(f)-a_*M_f$ with the exact $a_*$ there. The [switched identity](formal/Switching.lean) gives
\[
 \operatorname{mix}(R_{4:106})-S^0
 =J-H-a_*M_{F^0}-\operatorname{mix}(F^0-R)-\operatorname{mix}(R_{\ge107}) .
\]
Use $a_*\ge.999998 T/11$ by Switch §4, and $M_{F^0}\ge2.49008 T$ by Removal §§4 and 6 with the harmonic error. Switch bounds the last two absolute costs by $10^{-6}H$ and $5.221(.0000245)T^2/11$. Inserting (4), dropping its nonnegative credit, bounds this **net** sum divided by $H$ by 5.231011. To remove the edge of length four with largest log size at least .462, its lower estimate costs at most $(1.0002(.04468)+3.221(.00524))T^2/11$. Apply the switched upper estimate to the actual negative part, using the same piecewise Lipschitz and boundary calculation of Switch §6, and keep its centering subtraction. This gives 5.427375 for the net sum without that edge. These estimates fall short of the respective 2.90635 and 2.43062 projection budgets. They give no such upper bound on the raw signed sum without subtracting $S^0$.

The [checks](checks/coupled.txt) distinguish the slightly sharper internal enclosures from (4), which uses rounded inputs throughout the formal implications. None of the sufficient lower estimates on the mixed composite contribution follows from its single-label mass alone.
