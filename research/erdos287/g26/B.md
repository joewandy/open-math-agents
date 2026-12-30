# B · What one prime can force in the shifted determinant

**Reject a lower bound from each prime's own row alone. Park the normalised comparison.** Each row of an admissible selection, even with its full divisibility test, admits a fill with no determinant loss at that prime. Dividing by a squared Vandermonde converts the problem into a narrow signed sum. The residue comparisons directly touching the highest prime-power rows cannot reach its leading term alone.

## Two exact identities

Use the [setup](README.md) and write $B=I\setminus S$, $k=|B|$, $A=\sum_{s=m}^M1/s$, $L=\operatorname{lcm}(1,\ldots,M)$. Exactness is equivalent to
$$
 P'(0)=(A-1)P(0),\qquad P(x)=\prod_{b\in B}(x+b).
$$
This follows by differentiating the product. Coverage is equivalent to
$$
 D=|\operatorname{Res}(P(x),P(x+1))|=\prod_{a<b\in B}((b-a)^2-1)>0.
$$
Indeed, reducing the map $(f,g)\mapsto fP+gP(x+1)$, with both inputs of degree below k, modulo the monic P leaves multiplication by $P(x+1)$ on the remainder space. Division into quotient and remainder has determinant of absolute value one. The companion quotient block for f is the identity. Evaluating the remainder at the distinct roots $-a$ over the rationals diagonalises multiplication, giving the product of $1+b-a$ over ordered pairs. The self terms are one. Empty products are one. For a cover, $1\le D\le M^{k(k-1)}$.

For $q=p^j,\ j\ge1$, let $n_r$ count omissions congruent to r modulo q, with subscripts cyclic. Over the field of p elements the Sylvester rank is
$$
 2k-\sum_{r\bmod p}\min(n_r,n_{r+1}).
$$
In fact the common factor has this degree by root multiplicities. After dividing the polynomials by that factor they are coprime, so every kernel pair is a polynomial times the pair of reduced polynomials in reverse order with opposite signs. The multiplier can have degree less than the common degree. For $D>0$, counting each power in the ordered product gives the stronger exact identity
$$
 v_p(D)=\sum_{p^j\le M}\sum_{r\bmod p^j} n_r n_{r+1}.
$$
The two directions at modulus two both count. All nonzero factors have absolute value at most M.

## Test of divisibility from the exact sum

Fix a prime $p\le M$, $p^e\Vert L$. Exactness forces $W=\sum_{s\in S}L/s\equiv0\bmod p^e$. Terms away from the multiples of p already vanish there. Starting with **any** cover passing this test, keep its decisions on every multiple of p and select every other site. This preserves the endpoints, coverage, the entire row of choices at p and the full congruence. Every remaining omission is zero modulo p. The ordered factors are all 1 modulo p, so the new determinant is a unit and its matrix has full rank there.

This rules out any positive same-prime valuation lower bound from these data alone, including all tests at lower powers of p. It applies separately to each p. The fills can be different and they can raise W above L. This is why it does not disprove a bound exploiting the rational equation across several primes at once.

## One redesign with all denominator costs

Let $V=\prod_{a<b\in B}(b-a)^2$, $R=D/V$. Coverage gives
$$
 2^{-\max(k-1,0)}\le R\le 1.
$$
For each left omission other than the last, its positive distances to later omissions are distinct integers at least two. The product of $1-1/d^2$ over those distances is bounded below by the product over $2\le d\le M$, which telescopes to $(M+1)/(2M)$. Multiplying gives the estimate.

The power q contributes $\sum_r n_r(n_r-1)$ to the valuation of V. Subtraction gives
$$
 E_q=\tfrac12\sum_r(n_r-n_{r+1})^2,\qquad
 v_p(R)=\sum_{p^j\le M}(k-E_{p^j}),\qquad
 k\log L\le \sum_{p^j\le M} E_{p^j}\log p
 \le k\log L+\max(k-1,0)\log2. \tag{1}
$$
These are consequences of coverage alone. It is the combined sum, including the negative valuations of R, that would have to leave this interval.

**How much of (1) is seen at the multiples?** Let $c_q$ be the number of multiples of q in I. Every omitted site in residue 1 has a selected predecessor at a multiple of q. Every omission in residue $-1$ has a selected successor there. Thus $n_1,n_{-1}\le c_q-n_0$. The two incident terms satisfy
$$
 (2n_0-c_q)_+^2
 \le E_q^{(0)}=\tfrac12[(n_0-n_1)^2+(n_0-n_{-1})^2]
 \le (M/q+1)\,[n_0+(n_1+n_{-1})/2].
$$
Here $x_+=\max(0,x)$. The upper bound uses $(x-y)^2\le (M/q+1)(x+y)$ for counts in that range. For example, the exact sum forbids every prime in $(M/2,M)$ from being selected, since only that term can survive modulo the prime. If in I, its omission forces a contribution of at least one.

Every highest power $q=p^e\Vert L$ exceeds $\sqrt M$, since $pq>M$ and $q\ge p$. Even counting **all** powers above this cutoff,
$$
  \sum_{q=p^j>\sqrt M,\ q\le M} E_q^{(0)}\log p
   \le 2k(\sqrt M+1)\log M.
$$
Indeed each omission b contributes at most $\log b+\tfrac12\log(b-1)+\tfrac12\log(b+1)$ to the weighted counts by prime factorisation. Both neighbours lie in I. For $k>0$ the bound is a vanishing fraction of $k\log L$. Each binomial coefficient of order M divides L because the factorial valuation difference at every power is 0 or 1. Their sum is $2^M$, so $\log L\ge M\log2-\log(M+1)$. In particular the fraction is already below one throughout both [open intervals](README.md), where $M>2^{16945}$. For instance use $\log M\le M^{1/4}$ there. The case $k=0$ has $R=1$ and no gain.

The missing terms can be substantial. The incident-term estimate leaves open the surplus over a separately controlled baseline at accuracy $O(k)$. Reopen with a signed estimate for the rest of the residues and lower powers that uses exactness and puts the *total* outside (1), or with a coupled argument for the unnormalised determinant. Neither has been obtained.

[Controls](Controls.md) checks the two determinants and field ranks. [Stress checks](stress.py) compare the valuations, energies, fills and bounds for every small cover. The general arguments above are paper proofs.
