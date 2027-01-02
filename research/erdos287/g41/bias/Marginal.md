# Single-label score moments on the progression

**Paper transfer with exact numerical integrals.** The probability measure at a single eligible label in [the comparison](Comparison.md) is its original conditional distribution. Here $W_i$ denotes that measure divided by its prime probability. It has prime mass one. Use [fixed-divisor counting (3)](Fixed.md) at $q=1$. This step uses the original character and short-row estimates and needs review. The integral enclosures use rational arithmetic.

## The inputs to the two comparisons

Use the [original signed score](../credit/Score.md). Write $g=0$ on primes and $g=\min(f,1)$ on composites. The cap only changes large **positive** contributions and is only used in [the quartic](Quartic.md). Set $a$ equal to the number of prime factors with $\log_X p\in(15/42,41/84]$, $G=(-1)^{\omega+1}(1-a)$, and $D=1_{\{a=1,\ f\ge4/25\}}$. A prime has $G=1$ and $D=0$.

For each row below the unshrunken continuous integral at total log size one belongs to the interval starting at the displayed integer and ending one unit higher, in units of $10^{-12}$. The values include the prime contribution when present.

| Function | Lower endpoint |
|---|---:|
| $f$ | 999131759155 |
| $(-f)_+$ | 16107062806 |
| $f^2$ | 269153787101 |
| $g$ | 665720323663 |
| $g^2$ | 157712331742 |
| $g^3$ | 44204731808 |
| $g^4$ | 13596425319 |
| $Gf$ | 31168455399 |
| $D$ | 754551546578 |
| $Df$ | 226871052820 |
| $(-f-.12)_+$ | 213736340 |

Each corresponding integral under $W_i$ is within $10^{-8}$ of the printed lower endpoint after rescaling. Since each function vanishes off the eligible set, summing these one-label estimates with positive weights proportional to the actual prime counts gives the same enclosures for the total weighted scores divided by $H$. In particular
\[
 .999131\le\mu\le.999132,\qquad N/H<.016108.
\]

The final row is the remaining cost after charging at most $.12$ per surviving label for negative scores in [Pivot](Pivot.md). It gives a normalized cost less than $.000214$, since $.000213736341+10^{-8}<.000214$.

### From the normalized slice to integer values

For the slot rule use all the original shrunken bin endpoints and the two endpoints defining $a$. There are fewer than 64 intervals. In (3) of Fixed scale the weight by $10^{-48}$ since $|f|\le10^{12}$ and we use powers at most four. On assignments not meeting the simplex or the sample, impose the same cap on the weight if needed. This gives an absolute transfer error below $10^{-52}$ in the original units. For the one-slot term the prime is assigned directly.

Write $x_j=\xi z_j$ where $\xi$ is the true total, $1\le\xi\le1+.000001/k$. The new density contributes $1/\xi$, exactly the factor in the prime denominator. The resulting normalized slot assignments agree with the ideal ones except within $10^{-98}$ of an original bin endpoint or an endpoint of the extra cut. Whenever either answer is nonzero every $z_j\ge1/22$ and there are at most 20 slots, up to zero-measure faces. Indeed the ideal case of 21 requires all sizes to be $1/21$, and the actual lower cut has $21 x_j>1+10^{-100}$.

For a marked boundary slot in a length $r\ge2$ eliminate another variable by the sum, bounding its reciprocal and that of the marked slot by 22 each. The remaining free reciprocals give at most $(\log 22)^{r-2}$. With both signs and at most 64 endpoints the total possible loss is bounded by
\[
 2\cdot10^{48}\cdot64\cdot 2\cdot10^{-98}\cdot22^2
   \sum_{r=2}^{20}\frac{(\log22)^{r-2}}{(r-1)!}<10^{-40}.
\]
This handles signed lower and upper bounds, including the extra cut in $G$ and $D$. Each comparison holds pointwise for every allowed total, so averaging and dividing by the mean prime density maintains the bound. No change of sign is hidden in a one-sided estimate.

## Directed convolution on the simplex

[The calculation](checks/marginal.py) scales the log sizes by 84. This doubles the original 42-unit bins and subdivides bin 10 at 41 in the new units. Both pieces use the original score index. For a multiset $s$ of slots with interval endpoints $l_j,u_j$ let $K_s$ be the convolution of their functions $1_{(l_j,u_j]}(x)/x$. The integral for this multiset in prime units is
\[
 \frac{84 K_s(84)}{\prod_j m_j!}
\]
where $m_j$ is the multiplicity of the **subdivided** slot type. Scaling the $r-1$ free coordinates against the $r$ denominators gives the single factor 84. The factorials account for the orderings. Multiplying by the sum of the coordinates gives, for two or more slots,
\[
 zK_s(z)=\sum_j m_j\int_{z-u_j}^{z-l_j} K_{s-j}(w)\,dw.
\]
For one slot the left side is its interval indicator.

On a unit cell $[m,m+1]$ use $z=m+(1+y)/2$, $|y|\le1$. Store coefficients and a uniform error in units of $10^{-52}$. For the right hand side integrate the first cell from $y$ to 1, the last from $-1$ to $y$, and every cell in between in full. The cell integral carries the Jacobian $1/2$. Each per-cell error is multiplied by at most one before adding its multiplicity. In a primitive with denominator $2i$ the code rounds the coefficient down and adds one unit for each nonzero remainder, multiplied by the absolute endpoint and variable coefficients. If the last primitive term exceeds the polynomial degree it charges its absolute coefficient instead. This encloses the numerator on the full cell.

For division, with numerator coefficients $c_i$ and error $E$, take $d_{-1}=0$ and
\[
  2c_i-d_{i-1}=(2m+1)d_i+r_i,\qquad 0\le r_i<2m+1.
\]
The error of $\sum d_i y^i$ through degree $b$ is at most
$(2E+\sum r_i+|d_b|)/(2m)$ by multiplication back, using $2z\ge2m>0$. The checker rounds that error upward. It uses the left limit at 84. All densities with length at least two are continuous there, and the prime lies strictly inside its slot. It also checks each two-slot mass separately by integrating $84/(x(84-x))$ and enclosing the two resulting logarithms by the odd series for twice the inverse hyperbolic tangent, with the geometric tail included.

The [saved results](checks/marginal.txt) agree at degrees 24 and 32. Subdivision gives 4,055 profiles including the prime, comprising 3,396 positive scores, 625 negative scores and 34 zeros. The earlier [cell bounds](../credit/checks/price.txt) grouped the two pieces of bin 10 together and counted only composite profiles. The new integration changes neither the score rule nor the denominator.
