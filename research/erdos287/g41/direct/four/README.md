# The four smaller prime factors in the direct switch

**On the paper estimates for the reserved G41 progression, the signed contribution $B_4$ satisfies $-1.011363<B_4<3.256564$.** Here $B_4$ is the part of the remaining sum in [Switch §6](../../bias/Switch.md) with exactly four factors and largest prime strictly below $X^{.462}$. This result uses one prime incidence and a complete factorization at the same integer. The weighted denominator $H$ counts every original prime hit.

The simple switched square with coefficient 4.22 costs more than 3.24516 just on these four factors. This is a lower bound on the expense of that **specific estimate**. The actual signed sum could be much smaller or negative. Taking the full upper allowance of 3.256564 would leave a required upper bound of $-.876564$ on lengths 5 through 106 for the original 2.38 projection test. The two original corrected tests would need $-1.006564$ for separation or $-1.046564$ for payment after subtracting $D_{11}/H$ once. Thus more precise integration alone cannot meet those budgets by separate nonnegative charges.

## A one-dimensional integral

Write $s=.012$, $L=.474$, $z=L-s=.462$, $w=L-2s=.450$ and $\xi=\log_X t$. Denote by $A(t)$ the [residual](../../alternate/score/Rule.md) restricted to this part. In the order-free variables $x_i=\log_X p_i$ of a squarefree four-factor product, [Factors](../../alternate/score/Factors.md) gives zero when $\min x_i\le s$. Otherwise
\[
 w A(t)=3L-2s-\xi-\sum_{i<j}(L-x_i-x_j)_+,\qquad s<x_i<z .
\]
This is nonnegative, by the five cases there, and $A<1$. The formula holds at a pair sum equal to $L$. The upper cutoff $z$ belongs to the separately priced edge.

Let $M_j=V\sum_{t\in J_j} A(t)/|J_j|$ on the entire transformed interval before imposing the fixed residue. At total log size one the continuous mass is the integral of the displayed score against $dx_1 dx_2 dx_3/(24\prod_i x_i)$ with $x_4=1-x_1-x_2-x_3$. The 24 orders have equal weight. Define
\[
 K(u)=\int_{\max(s,u-z)}^{\min(z,u-s)}\frac{dx}{x(u-x)}
 =\frac{2}{u}\begin{cases}
 \log((u-s)/s),& 2s<u\le L,\\
 \log(z/(u-z)),& L\le u<2z,
 \end{cases}
\]
with zero outside. Each pair term has the same integral as the one with $u=x_1+x_2$. By symmetry of $K(u)K(1-u)$ about $1/2$, the resulting integral is
\[
 M(1)=\frac1{12w}\int_{1-2z}^{1/2}
       \big(3L-2s-1-3(L-u)_+\big)K(u)K(1-u)\,du.
\]
The factor three is obtained by folding only the constant half of the formula. The signed linear factor is retained inside this integration. [Exact arithmetic](four.txt) gives
\[
 .31674614939200 < M(1) < .31674614939201 .
\]

### Error bound

[The script](four.py) splits at $L$ and bisects each piece until on $u=c+hy$, $|y|\le 1$, all four linear denominators $u$, $1-u$, $u-s$ or $u-z$, and $1-u-z$ have center at least $8h$. It uses the degree 32 Taylor polynomials at $y=0$. For a series $\sum a_i y^i$ use the norm $\sum |a_i|4^i$, submultiplicative by convolution. The two reciprocals have norms at most $2/(1-2z)$ and 4. Each logarithm has constant below 4 since $z/s=38.5<e^4$ and its other terms have norm at most $\sum_{i\ge1}2^{-i}/i<1$. The linear factor has norm at most 4 on each piece. Including $1/(3w)$ the total norm is below $10^4$, so dropping degrees above 32 costs at most $10^4/4^{33}$ after integrating over an interval of length below one.

For each log constant, reduce the argument to $[1,2]$ by powers of two. Keep the odd terms through 61 in twice the inverse hyperbolic tangent series and bound the remaining tail by a geometric sum starting at exponent 63 with ratio $1/9$. The sum of all log errors per constant is below $2\cdot10^{-28}$ including downward rounding. Using the same norm on the other factors, the combined log and final cell rounding errors are below $10^{-22}$. This gives the enclosure above by exact integration of the truncated polynomials.

## Transfer and subtraction

Use the uniform prime estimates of [Removal §§1–4](../../alternate/reserve/Removal.md) and the [four-slot count](../../alternate/correlation/LargeFour.md) §§3–5, under their common reservation. For the unweighted count, hold three slots fixed. In the fourth variable the score is supported in an interval, is bounded by one, and has bounded variation below 20 by the affine formula. Thus the replacements by $dt/\log t$ there apply with an extra factor 20. The normalized error is below $10^{-30}$ by the scale bounds in [Fixed §2](../../bias/Fixed.md). Repeated products may be included with their ordered weights and removed with error bounded before normalization by $x/(X^s-1)$ for $x=\sup J_j$, since each integer has at most 24 orders. The same formula extends to the repeated sizes. For $\epsilon=|\xi-1|<k^{-100}$, rescaling all variables to total one moves either endpoint in each slot by less than $\epsilon$. Away from these strips the score varies by less than $20\epsilon$ and the density acquires the factor $1/\xi$. On all strips the scaled sizes exceed $.011$. Eliminate another variable when bounding the volume of a strip. These errors total below $10^{12}\epsilon$. In particular
\[
        .316746149391<M_j<.316746149393.
\]

For the weighted estimates use the proof of Switch §6 for the actual nonnegative part. In the four-slot discrepancy estimate all four variables here exceed $X^{.012}$, so the small conductor estimate applies to **any** chosen slot by the short endpoint argument of LargeFour §4. Both parts in the large conductor split exceed $X^{.012}$. Split the mesh at $s,z$. For boxes fully inside the product interval the formula changes by at most $100\delta/V$ in a box of relative mesh $\delta=\exp(-2V^{.1})$, even at a pair threshold since the positive part is Lipschitz. The error from this oscillation is bounded by the full box discrepancy plus twice its unrestricted mass divided by $\varphi(m)$, both multiplied by $100\delta/V$. The product endpoints use the boundary count of LargeFour §3. If repeated products are removed in discrepancy, their count among units in one class modulo $m$ is at most
\[
 \sum_{\substack{p>X^s,\ p\le\sqrt x\\p\nmid m}} (x/(mp^2)+1)
 \le x/(m(X^s-1))+\sqrt x .
\]
The unweighted sum for $m\le X^{.4993}$ is negligible before applying the same divisor-weight Cauchy estimate. The trivial individual error bound remains $100x/\varphi(m)$.

Each compatible assignment of the short rows and the prime majorant specifies a unit class for $T_j$, because $c_iT_i-c_jT_j=h_i-h_j$ on the common progression. The moving exponent is at most $.025+2(.237)=.499$. With $I_i$ the prime indicator and $d=T/k$, the [partner square](../../credit/Square.md) and the one-label transfer give
\[
 \left|\langle A(T_j)\rangle/d-M_j\right|\le10^{-5}M_j+10^{-9},
 \qquad 0\le\langle I_i A(T_j)\rangle/d^2\le4.22M_j+10^{-9}
 \quad(i\ne j).
\]
This step uses the actual shifted values in the counts. Independence between the two factorizations is never imposed.

There are $K-1=k/11-1$ possible other prime labels in the same group. With $b_*/d\in[.999999,1.000001]$ as in Switch §4,
\[
 B_4=\frac1H\sum_j\sum_{\substack{i\ne j\\g_i=g_j}}
    \left(\langle I_i A(T_j)\rangle-b_*\langle A(T_j)\rangle\right).
\]
Keep the same $M_j$ before subtracting. In units of $d^2$ use the bounds
\[
 -1.000001(1.00001M_j+10^{-9})
 \quad\text{and}\quad
 (4.22-.999999\cdot.99999)M_j+(1+.999999)10^{-9}.
\]
The overall factor is $k(K-1)d^2/H=(1-11/k)T^2/(11H)$ with $35\le T\le35.122$ and $.99999\le H/T\le1.00001$. This yields the two bounds claimed above. To check the cost of using $4.22M_j$ as the prime upper term even with favorable centering, use the lower endpoint for $M_j$ and the overall factor after subtracting the upper centering estimate. The cost exceeds $3.24516$. This comparison does not exclude a sharper majorant or a joint estimate.

## Exploratory tests and reproduction

[The pilot](pilot.py) and [its output](pilot.txt) are separate floating calculations. A linear program allocated centered densities from $-1$ to $3.22$ times approximate profile masses from [Proxy](../../bias/Proxy.md). The 54 allowed mark tests on that grid gave no saving to six decimals after the one-root sieve errors. Suppressing the errors saved about .07246 before multiplying by $T/11$. The synthetic binned mass of .279259 differs from the true integral, so the program is a search diagnostic only.

A second pilot varied the score cutoff $s$ with $L$ fixed. It used the log sizes of independent integration coordinates on a simplex, eliminating the largest one for residuals. It omitted sizes below .0003 for those residuals. With the charge $3.22R_++R_-$, the apparent four-factor savings mostly disappeared after including five through seven factors. Neither pilot establishes an arithmetic bound. A separate trial of smooth powers $(1-\log_X d/L)_+^\alpha$ also left excessive absolute costs after five factors and was set aside.

Run from the extracted research directory in the pinned non-root worker.

    bash g41/wide.sh - <g41/direct/four/four.py | cmp - g41/direct/four/four.txt
    bash g41/wide.sh - <g41/direct/four/pilot.py | cmp - g41/direct/four/pilot.txt

The first comparison checks the rational integration and numerical implications. Analytic distribution estimates require independent review and formalization.
