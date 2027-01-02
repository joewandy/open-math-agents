# A score for the actual factorizations

**Open estimate.** On the G41 progression it would suffice to bound the excess score on occupied groups by $0.042H$, where $H$ is the weighted count of all prime hits. That estimate has no proof here. The finite distributions in [the model calculations](Models.md) are used to design the score. None of their conditional independence properties is assumed in the arithmetic argument.

## One function and one remaining question

Use the weights and common reservation of [the short square](Square.md). Write $U_g(n)=1_{C_g(n)>0}$ and $O=\langle\sum_g U_g\rangle$. Define a label score $f$ as follows.

* A prime has score $1/3$. A composite with a repeated factor has score zero.
* For a squarefree composite $t$ let $x=\log_X p$ for each prime divisor. Use index $j$ if
\[
       (1+10^{-100})\max(2,2j-1)/42 < x \le (2j+1)/42,\qquad 1\le j\le21.
\]
If any prime has no index, give the label zero. In particular every scored composite has at most 20 factors since $\xi=\log_X t\le 1+.000001/k<1+10^{-100}$. Write $s$ for the multiset of indices. Its sum need not be 21.
* Use the second line of [dual.txt](checks/dual.txt), dropping the word and the level number. Let $q$ range over the 139 nondecreasing positive partitions of sizes 0 through 10 in increasing size and then lexicographic order. Let $c_q$ be the second block of 139 integers minus the first block, term by term. For $b_j$ copies of $j$ in $q$ and $a_j$ in $s$ put
\[
       f(s)=\frac{1}{3c_\varnothing}\sum_q c_q \prod_j {a_j\choose b_j}.
\]
This only uses the search output as a list of integers. [The exact calculation](checks/price.py) checks $c_\varnothing>0$ and $|c_q|\le10^5 c_\varnothing$. The absolute score is below $10^{12}$ by the subset count.

Write $Y_g=\sum_{i:g_i=g} f(T_i)$ and $N=\langle\sum_i (-f(T_i))_+\rangle$. The remaining target is
\[
 \boxed{\quad \Theta=\frac{1}{H}
    \left\langle\sum_g U_g\left(Y_g-\frac{H}{11}\right)\right\rangle\ \le .042.\quad} \tag{1}
\]
The centering uses the observed $H$. No equality between the sample mass and one is used. On every occupied group, primes pay $1/3$ each and the other values cost at most their negative parts. Thus
\[
 \frac{1}{3}\le \frac{O}{11}+\Theta+\frac NH.
\]
The paper bound below gives $N/H<.0165$. Consequently (1) would imply $O\ge 11(1/3-.042-.0165)> .086(35.122)(1.00001)\ge.086H$. This uses both sides of the single-prime estimate and the sharper upper rate in Square. Research Workspace [checks this implication](rw/real.rw) under [explicit assumptions](rw/real.json). The Lean result [wins_iff](formal/Occupancy.lean) then gives the required allocation. It would also suffice to have this calculation with a surplus over three times the sample mass.

One has to bound (1) on groups selected **after observing the primes**. In particular a small average over all labels is insufficient. Expanding the left side exposes $1/3$ from prime labels, the score of composites in groups containing primes, and $-O/11$. This explains both the strength of (1) and the danger of treating it as a routine error estimate. It is a different sufficient condition from the earlier signed pair sum. It can be stricter than the desired occupancy bound.

## Bounding the negative part

This is a conditional paper transfer using [Removal §§1–4](../alternate/reserve/Removal.md) and the many-slot distribution argument in [OneLargeCount §§2–3](../alternate/correlation/OneLargeCount.md). Those are analytic inputs awaiting review and formalization. The numerical integrals were checked separately.

For an upper estimate allow prime repeats in the ordered tuples, with weight $(-f(s))_+/r!$ for $r$ slots. This is exact for squarefree products and adds nonnegative mass elsewhere. The total weight per integer is at most $10^{12}$. The prime intervals are fixed for the entire sample and all primes exceed $X^{1/21}$. For an assigned index tuple apply the same product-box argument as in OneLargeCount, with interval cuts at the specified endpoints. The only coupled condition is that the product lies in the image interval $J_i$. In particular there is no sorting or moving cut within a box. The lower and upper endpoints of each slot can be handled in the stated character range by intersecting with the image upper bound. With $2\le r\le20$ the product of the other slots and the first slot separately exceed $X^{1/21}$ on the retained boxes. The $r!$ denominator absorbs the convolution multiplicity. Even summing the bounds for $21^{20}$ assignments at each of 20 lengths with factor $10^{12}$ consumes less than $\exp(.01 V^{.1})$ of the available error saving. In the weighted discrepancy estimate use $\exp(-.2V^{.1})$ in place of $\exp(-.3V^{.1})$. Boundary boxes and removal of nonunits use the same per-integer weight bound. The integral replacement follows by applying the prime estimate in each variable with the others fixed. Each range is an interval and the score is constant on an index tuple. The errors after summing the tuples are below $10^{-8}|J_i|/V$ by the same bounds.

At total log size $\xi$, pass from each size $x_j$ to $z_j=x_j/\xi$. The density picks up the factor $1/\xi\le1$. The shrunken bins above guarantee that every $z_j$ lies in the original unshrunken bin
$[\max(2,2j-1)/42,(2j+1)/42]$ for its assigned index (here $j$ denotes that index). Grouping orderings by the multiset $s$, an upper bound in prime units is therefore
\[
  \sum_s \frac{(-f(s))_+}{\prod_j a_j!}
       \int_{\substack{\sum z_i=1\\z_i\ {\rm in\ assigned\ bins}}}
             \frac{dz_1\cdots dz_{r-1}}{\prod_{i=1}^r z_i}.
\]
Each integral eliminates one coordinate by the sum, without a surface area factor. End faces of zero volume can be discarded here.

For the transfer with $P^2$, every prime factor exceeds the support of the short coordinates. The product always avoids their divisibility tests at label $i$. Apply the one-label expansion of Removal §4 without a divisor polynomial on any other label, so the moving exponent is only $.025$. The only local factor needed is $A_i/(I^k\rho V)\le1.00001d$ from that argument. In particular the factor from conditioning does not raise an approximation to the power $k$. The coefficient and endpoint errors are below $k^{-5}$ per label by the transfer above and Removal. The integral upper bound is $.01639621$ by [the directed calculation](checks/price.txt). With $H\ge.99999T$ this gives
\[
 \frac{N}{H}\le
 \frac{1.00001(.01639621+10^{-8})+k^{-4}/T}{.99999}<.0165 .
\]

## Checking the integral

The [pilot](checks/rounding.py) tried three rules on a continuous simplex. In each dimension it samples all but the largest size from the log-uniform density on $[.01,1]$, takes the remaining size by subtraction and keeps it only if it is largest. The weight is the reciprocal of that size times the volume in the sampled variables divided by $(r-1)!$. The two seeds and 200,000 trials per dimension, lengths 2 through 14, are recorded in [rounding.txt](checks/rounding.txt). Higher lengths were omitted there. Using upward rounding at .0474 per slot with threshold $1/21$ gave net score divided by mean near .258. Nearest rounding at the same threshold gave about .318. This ratio ignores group selection. It served only to choose a rule.

[price.py](checks/price.py) enumerates every nondecreasing multiset whose bin interiors can meet the simplex. The 3,886 multisets contain 573 with negative score, 3,282 with positive score and 31 with zero. It also computes enclosures for the ideal signed and squared scores, including the prime contribution. Only the negative upper bound is needed above. The code uses integers and fractions. On a grid of size $G=42b$ write $Gz_i=d_i+u_i$ with $0\le u_i<1$. Bound $1/(d_i+u_i)$ between $1/(d_i+1)$ and $1/d_i$, rounding outward in units of $10^{-10}$. The change of variables contributes one overall factor $G$. For a given sum of the $d_i$ use $t=G-\sum_i d_i$. The slice of the unit cube has density
\[
 \frac1{(r-1)!}\sum_{j=0}^{t}(-1)^j {r\choose j}(t-j)^{r-1}
 \qquad(1\le t\le r-1).
\]
This follows by inclusion and exclusion on the coordinates above one in the simplex volume, followed by differentiation. Polynomial multiplication counts the cell choices by sum. The encoded digits exceed $(2b\,10^{10})^r$, so carries cannot mix the coefficients. The grids 168, 336 and 672 give nested bounds. No interval result asserts a joint distribution of labels.
