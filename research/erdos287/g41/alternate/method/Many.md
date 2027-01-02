# Bounding both sides when there are at least 300 factors in total

Use the [G41 scoring rule](../score/Rule.md) on [the common reserved progression](../reserve/Removal.md). At the original threshold the absolute contribution to the signed sum from pairs having at least **300 distinct prime factors in total** is less than $.001 T$. This includes mixed pairs with a four-factor value on one side and at least 296 factors on the other. It does not assert that such pairs are rare under an independence model. It bounds their actual weighted contribution. The derivation below is a paper argument for review. The Lean file verifies the counting and summation from the marked-product estimate (1).

In particular $R_i$ vanishes unless $T_i$ is squarefree with at least four factors and all its prime log sizes lie in $(\eta,.526001]$, with $\eta=10^{-8}$. In the short sum $D$ every retained coefficient has absolute value at most one. Indeed if a log size reaches $L-s=.462$, the others have total size at most $s=.012$. Otherwise, when at least two sizes exceed $s$, the sum of their scores is at most $(L-2s)/.450=1$. The cases of at most one nonzero score are immediate.

Fix distinct labels $i,j$. Work on nodes where both factors can contribute. The two prime sets are disjoint since all these primes exceed $X^\eta$, whereas all primes of the shift differences divide the fixed modulus and are smaller. Tag the factors by their label. Write $r$ for their total count and $x_p=\log_X p$. Then $|R_iR_j|\le 2^r$ and $\sum x_p\le 2.000002$.

## 1. Marking a subset

For $j_0\ge0$ put $n=300+3j_0$, $\ell=144+j_0$. Restrict to $r=n,n+1,n+2$. Call a subset of $\ell$ tagged factors affordable if the product is at most $X^{.970}$. Write $H$ for the number of affordable subsets. A uniformly chosen subset has expected total log size at most $(12/25)2.000002<.99(.970)$. Thus at least a hundredth of the subsets are affordable. Here the only randomization is a finite count on each individual pair of integers.

With the brackets of Rule and $d=T/k$, we claim
$$
   \left\langle \mathbf1_{\rm block}\,\ell! H\right\rangle
       \le 5\cdot 10^{16}\ d^2\,36^\ell . \tag{1}
$$
The indicator includes both eligibility conditions and the count restriction. Empty blocks cost nothing.

## 2. Cost of a marked product on the progression

Use the upper block polynomial $B$ of [Transfer, section 1](../score/Transfer.md) with the omitted prime of [Removal, section 4](../reserve/Removal.md). Its local truncations are nonnegative and equal one on zero hits. On the retained nodes $B(T_i)B(T_j)=1$. Expand the positive marked count over all ordered lists of $\ell$ distinct primes in the indicated range, with each prime sent to one of the two labels and with their product at most $X^{.970}$. Drop the block and eligibility restrictions after multiplying by the two upper polynomials. This is an upper bound on the actual progression, including when the omitted prime is below the wheel.

For each assignment the complete residue density for the marks is the product of $1/p$. The assigned congruences prescribe the original roots of the two forms on the same argument. All marked primes exceed the wheel, the reserved prime and all short row primes. They are disjoint from the blocks of both upper polynomials. The sum of these densities, including both choices of label, is at most
$$
       \left(2\sum_{X^\eta<p\le X^{.526001}}\frac1p\right)^\ell
       \le 36^\ell.
$$
Here $\log(.526001/\eta)<17.78$ and the explicit reciprocal prime bound in [Complete, section 2](../score/basis/prior/Complete.md) at these endpoints costs less than $.01$.

For clarity, the complete expectation of $P^2 B(T_i)B(T_j)$ divided by $I^k$ is at most $4.1 d^2/\eta^2$. Condition on the exact hits on either label in the blocks. Remove them from the two short rows as in the two-coordinate calculation of [Composites](../score/basis/Composites.md). Each forced prime costs at most $3$ per row, including absence, the hit and all the other possibilities. At the remaining primes the local probabilities on other labels are $1/(p-2)$, and both tested coordinates have deterministic factor $1/p$ if selected. Summing those coordinates absolutely costs $J^2$ per row. For $p>Z$ the local matrix of second moments has absolute row sums at most $1+4k/p^2$ at the constant and $(1+8k/p)/p$ at an active label by direct expansion. Bound the quadratic form by the squared coefficients times these row sums using $2|ab|\le a^2+b^2$. Expand the active excess over subsets of a label's prime factors. Summing $y(m)^2/m$ over multiples of a squarefree product $q$ costs at most $I/q$ by monotonicity. The product of all corrections is below $\exp(12k^2/(Z-1))<1.00001$. Thus the conditional cost with $a$ total hits is at most $1.00001\cdot 9^a J^4/I^2$.

The probability of no hits on either label is at most the square of the single-label bound $2/(\rho\eta V)$ since $1-2/p\le(1-1/p)^2$. For a block with truncation $m=4096+2b$, the probability of $h$ total hits relative to none is at most $3^h/h!$ by the elementary symmetric sum bound and $\sum 2/(p-2)\le3$ on that block. A nonzero term other than no hits needs $h>m$. Bounding the two block factors together by $2^h$ and including $9^h$ costs at most $\sum_{h>m}54^h/h!<2\cdot 10^{-m}$. This uses $h!\ge(h/e)^h$. The product of the block corrections is below $1.00001$. These estimates give the claimed $4.1$ with $d=J^2/(I\rho V)$.

For the interval error the total exponent is at most
$$
 .025 + 2(.00008196) + .970 = .99516392 .
$$
Each short row with product $a$ has at most $k^{\omega(a)}$ assignments. The absolute sum of indicator coefficients per assignment is at most $2^{\omega(a)}$. Each upper polynomial uses at most $X^{.00008196}$ terms. For each marked product $c$ there are at most $\ell!2^{\omega(c)}$ lists. Only nonempty blocks are needed, so $\ell\le 200000200$, $\log(\ell!)<10^{10}$. On all these squarefree products, $(2k)^{\omega(a)}\le a^{1/(10k)}$ since all primes exceed $Z$. For each expanded term the count differs from its complete prediction by at most one before division by $N_0 I^k$ (incompatible classes give zero). By $N_0\ge X^{1-1/(10k)}$ and $I\ge1$ the total error is less than $X^{-.004}$, smaller than $d^2$. This proves (1). No large-modulus distribution result for primes is used for this estimate.

## 3. Summing the blocks

Write $(n)_\ell=n(n-1)\cdots(n-\ell+1)$. We have
$$
 15\cdot10^{23}\,2^{j_0}\,2^n\,36^\ell\le (n)_\ell.
$$
The base is an integer comparison. In one step the left grows by $576$. The right grows by at least $(n+3)(3/2)^2$ since $(n+3)_{\ell+1}=(n+3)(n+2)_\ell$ and $3\ell\ge n+2$. Thus $2^r\le 400\,\ell! H/(n)_\ell$ gives an upper bound $.0000135\,2^{-j_0}d^2$ per ordered pair for that block. Summing geometrically, using $|A_r|\le1$ and at most $k^2$ ordered pairs, bounds the total absolute cost by
$$
 .000027\,T^2\le .000972\,T<.001T.
$$
The [Lean calculation](Mark.lean) proves the marking lemma, the uniform integer estimate, the implication from (1) with the pointwise bound, and the summation inequalities. It does not formalize the prime estimates, the block sieve or (1) itself. No statistical independence between the two integer values is needed.

## 4. Relation to the remaining estimate

A separate [four-factor calculation](../correlation/Paired.md) gives a bound $.354T$ when both counts are four and both largest primes have log size at least $.462$. Those pairs are disjoint from the present tail. These two estimates alone would leave 8 through 299 factors in total, excluding that four-by-four region.

The [one-sided argument](../correlation/OneLargeCount.md) covers every pair with at least 140 factors on either side. It includes the entire tail proved here and gets the same allowance of $.001T$. The [actual partition](PairSplit.lean) uses that stronger range once. It remains to bound the signed sum by $.325T$ when each value has 4 through 139 factors, excluding the specified four-by-four case. All other mixed terms remain. The factors have unbounded size as the maximum varies.
