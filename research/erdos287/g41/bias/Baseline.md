# What changes when the deleted label is prime?

**An arithmetic estimate for the part explained by eligibility.** Apply the two actual ways of selecting a label in [Deletion](Deletion.md). In either case remove the chosen label. Record which of the others are squarefree with no prime divisor through $X^{10^{-8}}$. Use only that information to predict the remaining test value by the independent conditional rule defined below. The difference of the two average predictions is less than **.000003** in absolute value. The difference of the actual remaining test values still needs an upper bound of .00857.

The estimate for the eligibility pattern is on the original progression, including the bias in selecting the label. The prediction is a defined function of the pattern. No assumption is made that it equals the conditional mean under the true measure. The argument uses the ordinary character and row estimates of [Mask](Mask.md) and [Removal](../alternate/reserve/Removal.md), which need independent review and formalization.

## 1. One real prime and two other labels

Retain $B_j,p_j,L,d$ of Mask. Thus $B_j$ is eligibility, $p_j=\langle I_j\rangle/\langle B_j\rangle$, $|p_j L-1|<10^{-12}$, and $p_j\le 2.1\cdot10^{-8}$. Write $K=k/11$. From (2) and (7) of Mask and the ordinary rounding error there,
\[
 |t/(Kd)-1|,\ |m-1| < 2\cdot10^{-8}.
\]
For distinct $i,j,l$ the extra arithmetic input is
\[
 \left|\frac{\langle I_i B_j\rangle}{d^2 L}-1\right|<2\cdot10^{-7},
 \qquad \langle I_i B_j B_l\rangle\le(1+2\cdot10^{-7})d^3 L^2.        \tag{1}
\]
Here is the transfer. First omit the reserved prime in testing the one or two other labels and ignore repeated factors above the cutoff. Use the even block factors of Mask §2, and the minorant there for one other label. On the anchor all the divisibility indicators in $P$ are zero. The support exponent in addition to the fixed progression modulus is at most $.025+2(8197)10^{-8}<.026$. The sum of absolute coefficients at a squarefree moving modulus $q$ is bounded by $10^6(1+V)^{2k+2}(10^9 k)^{\omega(q)}$ as there. A compatible assignment gives a single unit class for $T_i$, with no reserved prime in its modulus. This fits the weighted estimate in Removal §§2–4 since $(10^9k)^{\omega(q)}\le\tau(q)^{16k}$. The error after applying that estimate at both endpoints, removing prime powers and dividing by the original normalization is below $k^{-10}$, by the same bounds as for (7) of Mask. The endpoint logarithm changes the main term by relative error below $V^{-.995}$.

In the resulting complete-cycle main term, conditional on avoiding the anchor, all other roots have probability $1/(p-1)$. If there are $b=1,2$ other labels, the no-hit contribution is
\[
 \frac{A_{b+1}}{I^k\rho V}
       \prod_{Z_{\rm wheel}<p\le X^\eta,\ p\ne p_*}
       \left(1-\frac b{p-1}\right),\qquad \eta=10^{-8}.
\]
The product is within relative $10^{-12}$ of $(L/(\rho V))^b$. Compare each factor with $(1-1/p)^b$ at cost $20/p^2$, and allow the omitted reservation at relative cost at most $4/p_*$ if present. This holds on either side of the wheel cutoff since the wheel excludes the reservation.

The estimates for $A_{b+1}$ and for forced roots in Mask (2)–(3) extend to three labels. At most six short coordinates in the two rows use the selected labels. Even after subtracting $6\cdot10^{-14} V$ the reserve is still above $.000009V$. Replace $p-2$ by $p-3$ in the reciprocal bound, with the same bound one on each block. Each prime in a faulty block still has at most two owners because the anchor cannot be hit. The row removal and factorial tail estimates are unchanged. Thus $A_{b+1}/M_{b+1}$ is within $10^{-8}$ of one and the additional cost of the block bounds is below $10^{-100}$ in the same relative units.

Only the lower bound for $b=1$ requires putting the reservation back. Bound the cost of $p_*\mid T_j$ by dropping $I_i$ and applying the ordinary one-label upper block estimate with that extra prime by residue counting. The prime is outside the rows and its exponent is below $10^{-12}$. This costs at most $2Ld/p_*$, negligible relative to $Ld^2$ since $p_*>k^2$. The cost of repeats at $j$ after dropping the anchor is at most $X^{-10^{-9}}$ by Mask §2. This proves (1). In particular no prime distribution theorem at a modulus containing the reserved prime is needed.

## 2. The remaining eligibility pattern

Let $\lambda_i=\sum_{j\ne i}B_j p_j$ within the group. Use either probability from [equation (1) of Deletion](Deletion.md). Under **each** of these actual measures,
\[
 \left|\mathbf E\lambda_i/t-1\right|\le 3\cdot10^{-7},\qquad
 \mathbf E\lambda_i^2\le(1+3\cdot10^{-7})t^2,\qquad
 \mathbf E(\lambda_i-t)^2\le9\cdot10^{-7}t^2.                         \tag{2}
\]
For the prime choice, sum (1) over $K(K-1)$ ordered pairs per group and divide by $t$ for the mean. In the second moment use at most $K^3$ triples per group and charge repeated partners by $(\max p_j)\mathbf E\lambda_i$. For the ordinary choice use (4) of Mask with the deletion factor $(K-1)/K$ for the mean, discard the deletion restriction on distinct pairs for the upper bound, and divide by $m$. In both calculations the $p_j L$ error is below $10^{-12}$ per occurrence. Relative to $t$ or $t^2$ the denominators require at most two or three factors $1\pm 2\cdot10^{-8}$ respectively. Expansion around $t$ gives the last inequality.

## 3. A baseline computed only from the recorded labels

For fixed $n,g,i$ let $G_i$ be the mean of $F_i$ after independently drawing every other eligible label from its own original distribution conditional on eligibility. All other labels are fixed. They score zero and cannot be prime. Each replacement uses the conditional law $p_j W_j$ of [Comparison](Comparison.md). Thus $G_i$ is a function of the original mask and the deleted index.

For a nonnegative real argument $x$ put $H(x)=\mathbf E h(N_x)$ where $N_x$ has the Poisson distribution of mean $x$. This is an auxiliary function. The series gives $H'$ and $H''$ by the first and second forward differences of $h$. The function $h$ is positive, decreasing and convex, so all three functions are bounded in magnitude by $.301$. Set
\[
 w=.66579843,\qquad g(x)=(wx/t-1)H(x).
\]
Expanding the two factors separately gives
\[
 |g(x)-g(t)-g'(t)(x-t)|
 \le .301\left(w/t+(1-w)/2\right)(x-t)^2,\qquad
 |g'(t)|\le .301(w/t+1-w).
\]
Under either choice (2) implies $|\mathbf E g(\lambda_i)-g(t)|<.0000013$.

To pass from $g$ to $G_i$, let $H_B$ be the expectation of $h$ at the sum of the independent Bernoulli prime indicators of the other eligible labels. Write $H_{B,-j}$ for the same quantity omitting partner $j$. With $w_j=W_j[f]-1/3$, the exact formula is
\[
                 G_i=-H_B+\sum_{j\ne i} B_j p_j w_j H_{B,-j}/t .
\]
Indeed a nonzero composite score excludes a prime at the same label. By [Marginal](Marginal.md) we have $|w_j-w|<2\cdot10^{-8}$ and $|w_j|<1$. Removing one Bernoulli costs at most $.301 p_j$. Replacing the independent Bernoulli variables by independent Poisson variables of matching means costs at most $.301\sum B_j p_j^2$ for $H_B$. For one Bernoulli of parameter $p$ the total variation distance from the Poisson law is $p(1-e^{-p})\le p^2$ by comparing masses, and the individual errors add by telescoping. With $p_{\max}=2.1\cdot10^{-8}$ this gives
\[
 |G_i-g(\lambda_i)| \le .301\left[
 p_{\max}(\lambda_i+\lambda_i^2/t+\lambda_i/t)+2\cdot10^{-8}\lambda_i/t
 \right].
\]
Its expected cost is below $.000000053$ by (2). Thus
\[
 \boxed{|\mathbf E_P G_i-\mathbf E_R G_i| < .000003.}                \tag{3}
\]
[Exact checks](checks/baseline.py) and [their results](checks/baseline.txt) verify the numerical allowances. An earlier rounding of $w$ was too coarse for the stated tolerance. The value above uses the tighter single-label enclosure.

The remaining sufficient estimate is
\[
          \mathbf E_P(F_i-G_i)-\mathbf E_R(F_i-G_i)\le .008567.
\]
There is no bound this strong here. The mask accounts for which labels can still be prime. What remains is the dependence of the test on the true prime and composite outcomes among them. Equation (3) bounds the effect of changing the mask in the specified prediction. It supplies no general bound on how well the prediction fits those outcomes.
