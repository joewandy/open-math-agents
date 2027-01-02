# Conditional moments of one label

This excerpt uses the original notation $Y_0$ for the top of the blocks. In this argument use $Y_0=X^\eta$ with $\eta=10^{-8}$, so $h=\eta e^\gamma$ in the last estimate. Exclude the reserved prime as in [the transfer calculation](../../../reserve/Removal.md). The polynomial $B$ is defined in [the score calculation](../../Transfer.md).

## 2. The short weight under conditioning

Fix a label $i$. In the complete cycle, $1_{p\mid T_i}$ has probability $1/p$ independently over $p$. Different labels at a fixed prime are mutually exclusive. Account for this when multiplying by $P^2$.

Write $S$ for the exact set of small primes in $(Z,Y_0]$ selecting $i$. For the polynomial of g41/formal/moment/G41Polynomial.lean we have
$$
 E(P^2\mid S)\le 1.00001\cdot 9^{|S|}J^2 I^{k-1}. \tag{2}
$$
Here $I,J$ are the actual harmonic sums with reservation 1. To prove this, remove the primes of $S$ from a short row. At each such prime the absolute multiplier at $i$ is at most one, and at any other label is $1/p$. Including absence costs at most $2+(k-1)/p\le3$. Removing a prime increases or preserves its decreasing weight $y$. For primes outside $S$ in the short polynomial, a factor on coordinate $i$ is exactly $1/p$. Summing that coordinate absolutely costs at most $J$. Thus at a remaining squarefree assignment $(m_l)_{l\ne i}$ the coefficient is bounded by $3^{|S|}J\prod_{l\ne i} y(m_l)$.

At any remaining prime the conditional root law is uniform over the $p-1$ residues avoiding $i$. Use local functions 1 and $1/p-\mathbf1_{p\mid T_l}$ for the other labels. In their Gram matrix the absolute row sum at 1 is at most $1+2k/p^2$. At an active label it is at most $(1+4k/p)/p$. Indeed, the mean has magnitude $1/(p(p-1))$, the second moment is at most $1/p+2/p^2$, and each off-diagonal second moment has magnitude at most $2/p^2$. The product Gram matrix factors across primes. Bound its quadratic form by the sum of squared coefficients times absolute row sums using $2|xy|\le x^2+y^2$.

The inactive factors cost at most $\exp(2k\sum_{p>Z}p^{-2})$. For one coordinate the sum of $y(m)^2\prod_{p\mid m}(1+4k/p)/m$ is at most $I\prod_{p>Z}(1+4k/p^2)$. Expand over squarefree divisors $d\mid m$ and use $\sum_{m:\ d\mid m}y(m)^2/m\le I/d$ over allowed multiples by monotonicity. Together this costs at most $I^{k-1}\exp(6k^2/(Z-1))$. Since $Z\ge k^{902k}$, this gives (2).

Use [Rosser and Schoenfeld, Theorems 5 and 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) with the weaker error $10/\log x$ in the prime reciprocal sum and relative error $10/\log x$ in the prime product. In any nonempty block the starting logarithm is at least $(\log Z)/2$, so $\sum_{p\in B_j}1/(p-1)\le1$.

The probability of $s$ selected primes in one block divided by the probability of none is at most $1/s!$, by expanding the elementary symmetric sum of $1/(p-1)$. For $l=2,4$ the extra weighted contribution beyond zero hits, divided by the probability of none, is at most
$$
 \sum_{s>m_j}\frac{144^s}{s!}\le 2(1/5)^{m_j}
$$
since $9^s(2^s)^4=144^s$ and $s!\ge(s/e)^s$. The product of the block correction factors is below 1.00001 by the geometric series. The probability of no small hits is at most $1.00001 e^{-\gamma}/(\rho\log Y_0)=1.00001/(\rho h V)$. Hence
$$
 E[P^2 B(T_i)^l]\le 1.00001^3\frac{J^2 I^{k-1}}{\rho h V},\qquad l=2,4. \tag{3}
$$
