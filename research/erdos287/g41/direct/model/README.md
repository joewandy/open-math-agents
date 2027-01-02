# How much do the 150 tests tell us about prime separation?

**The current one-root error bounds permit a continuous model in which no two prime groups are separated.** This remains true at a quarter of the stated sieve errors for all 150 whole-bin tests. Requiring exact moments excludes this particular construction, as does reducing the sieve errors to three percent. These are bounds for one class of comparisons. No model here satisfies the full common-integer requirement of G41, and the precision thresholds are sufficient, not optimal.

## The comparison

Take $N=65$, $z=4$, $\eta=z/N$ and let $W$ be the following finite measure. Its prime state has mass one. For each length $2\le r\le16$, put mass
\[
 \frac{dx_1\cdots dx_{r-1}}{r!\prod_{i=1}^r x_i}
 \quad\text{on}\quad x_i>\eta,\qquad x_r=1-\sum_{i<r}x_i.
\]
Include every ordering in the integral. Let $W_s$ denote the mass of the multiset $s$ of bins $\lfloor N x_i\rfloor$. All composite bin boundaries have measure zero. Use the 150 keys of [the fixed table](../checks/marks.json), independently of its coefficients. A mark $q$ with $b_i$ copies of $i$ has value $A_q(s)=\prod_i\binom{a_i}{b_i}$ on a profile with $a_i$ copies. The empty mark is one. On the prime only that mark is nonzero.

Choose a triple of consecutive groups uniformly on the eleven-cycle. For a signed change $\delta$ require
\[
 -\tfrac38 W_s\le\delta_s\le W_s,\qquad
 \sum_s\delta_s=0,\qquad \delta_{\rm prime}=1.                  \tag{1}
\]
Take $k=11\cdot 2^{4079}$, $35\le T\le35.122$ and $d=T/k$. At a label in the triple use mass $d(W+\tfrac83\delta)$ and outside use $d(W-\delta)$. In either case put the balance $1-d\sum_s W_s$ at an inactive state with every mark, including the empty one, zero. The balance is positive by the density bound below. Within a profile retain its conditional continuous law. Draw labels independently given the triple. This independence describes the synthetic model only.

Each label has its full marginal $dW$ by the probabilities $3/11$ and $8/11$. Outside the triple there are no primes. Consequently $H=T$, the mean occupied count $O$ is at most three and $O/H\le3/35<.086$. This respects the exact count correction at every point. The ratio of the within-group second moment including the diagonal to $H$ is $1+(1-11/k)T/3$, since distinct labels of the same group are jointly prime with probability $(11/3)d^2$. Given a prime at one label, a different label in the same group is sampled from the inside law. After conditioning on any positive-mass event of one label, every other label has a mixture of the two laws. Each is dominated by $11/3$ times the marginal on the profile space, which also fits the switched 4.22 bound for nonnegative profile tests.

## Enclosing the entire continuous measure

For a composite multiset $s=(i_1,\dots,i_r)$ write $j=N-\sum i_a$ and $m_s=\prod_i a_i!$. Only $1\le j<r$ has positive volume. In coordinates $Nx_a=i_a+y_a$, the unit cube slice with $\sum y_a=j$ has volume in its first $r-1$ coordinates
\[
 V_{rj}=\frac{\sum_{u=0}^{j-1}(-1)^u\binom{r}{u}(j-u)^{r-1}}{(r-1)!}.
\]
This follows by inclusion-exclusion for the truncated cube and differentiation at $j$. The density is continuous there for $r\ge2$. The factor from rescaling is $N$, and the $r!/m_s$ orders cancel $r!$ up to $m_s$. The function $\prod_a(i_a+y_a)^{-1}$ is log-convex and therefore convex. The slice mean is $(j/r,\ldots,j/r)$, giving a lower bound by Jensen. For an upper bound, every point is a convex combination of the binary vertices with exactly $j$ ones. Average the vertex upper bound over coordinate permutations. The slice measure is symmetric, and each vertex then has equal weight. This gives
\[
 \frac{N V_{rj}}{m_s}\frac{r^r}{\prod_a(ri_a+j)}
 \ \le W_s\le\
 \frac{N V_{rj}}{m_s}
 \frac{[t^j]\prod_a(i_a+1+i_at)}
 {\binom rj\prod_a i_a(i_a+1)}.                                    \tag{2}
\]
[The verifier](calibrate.py) rounds outwards to multiples of $10^{-25}$ per profile. It counts 79,707 composite profiles and checks completeness by counting ordered compositions for each $(r,j)$. All test keys use bins 4 through 16 only. Pooling composites by these visible entries gives 46,743 classes. A signed change on a class obeying (1) can be distributed proportionally to the actual $W_s$ within it. This preserves every full marginal in the unconditional mixture. The prime is kept separate from composites with no visible entries.

## Exact moments

Use the first vector in [the certificate](witness.json) divided by eight as coefficients $c_q$ in the file order of the fixed table. The polynomial $P=\sum_q c_q A_q$ equals one at the prime. Write $\Delta_q=\sum_s\delta_s A_q(s)$. If all $\Delta_q=0$, then (1) and (2) imply
\[
 \delta_{\rm prime}=-\sum_{s\ {\rm composite}}\delta_s P(s)
 \le \sum_{s\ {\rm composite}} W_s\left(\tfrac38 P(s)_++(-P(s))_+\right)
 \le .987884494208.
\]
Thus even allowing arbitrary changes in every invisible bin cannot achieve unit shift under exact moments. This polynomial excludes the proposed calibration, not every law with no separated pair.

## One-root allowances

Use the following precise finite tests from [the one-root calculation](../checks/coupled.py). Put $l=e^{-\gamma}$ and
\[
 \Lambda_q=\frac{N l}{z\,\prod_i b_i!}
                   \prod_{a\in q}\log((a+1)/a).
\]
Under the continuous measure the mark mass $W[A_q]$ differs from $\Lambda_q$ in relative value by at most
\[
 b(q)=\frac2{(\lfloor (N-\sum q-|q|)/z\rfloor+1)!}.
\]
Indeed after selecting the marked slots, the remaining total $v$ is at least $(N-\sum q-|q|)/N$. At least one unmarked slot remains. Their unrestricted density at $v$ is $w(v/\eta)/\eta$ from [Mask §3](../../bias/Mask.md). This follows by multiplying the density by $v=\sum x_i$ and cancelling one coordinate in each summand, which gives the recurrence there. Use $l\ge1/2$ and the factorial diameter bound on $w$. The multiplicity for the selected slots leaves $1/\prod b_i!$. In particular the total mass is at most $1/\eta$. The reference $21l$ is between 11.790649154902 and 11.790649154907 by [Survival §4](../../bias/Survival.md). The logarithm lower and upper bounds use the first eight odd terms in the inverse hyperbolic tangent series at $1/(2a+1)$ multiplied by two. The remainder is below $10^{-15}$.

For upper and lower relative errors use the one-root arrays $U,L$ in units of the scale of [the recursion](../../bias/checks/pivot.py), with grid 640 and 55 iterations. The script checks both recursive inequalities and monotonicity. The sieve error for a whole mark integrates the appropriate array against its positive logarithmic weight. The indices for all marked products are between
\[
 j_-=\left\lfloor640\frac{.474N-\sum q-|q|}z\right\rfloor,\qquad
 j_+=\left\lfloor640\frac{.474N-\sum q}z\right\rfloor.
\]
Thus $e_q=\min(U_{j_+},L_{j_+})$ after rescaling is a lower bound on **both numerical allowances**. This compares with the quoted error budgets, without claiming that the arithmetic errors attain their bounds.

Use the second and third entries of the certificate on the 5,020 visible classes whose rounded lower mass $a_s$ in (2), after pooling, is at least $10^{-5}$. Take lexicographic order. The symbols plus and minus mean $u_s=1,-3/8$ respectively. A star takes the next integer in the last vector divided by $10^9$. Use zero on all other composites. Then
\[
 D=-\sum_s u_s a_s>1.00511555,\qquad
 \delta_s=u_sa_s/D
\]
on composites, with unit prime change. Since $-3/8\le u_s\le1$ this proves (1), including the exact empty mark. For each whole mark the [integer check](checked.txt) gives
\[
 \frac{(8/3)|\Delta_q|/\Lambda_q+b(q)}{e_q}
       \le .243735544423 < \tfrac14 .
\]
This covers either state and every mixture after conditioning on one other label, with the partner's mark mean divided by $d$.

For comparison, suppose the same-group prime-conditioned allowances for each mark were only $.03$ times the stated sieve errors. In this model the inside mean after dividing by $d$ is $W[A_q]+(8/3)\Delta_q$. In the exact-moment argument one must now add $\sum c_q\Delta_q$ to the cost. The empty term vanishes. Bound each other term from above by
\[
 \tfrac38 |c_q|\Lambda_q\big(b(q)+.03 E_q\big)
\]
using the rescaled $E_q=U_{j_-}$ for positive coefficients and $L_{j_-}$ for negative coefficients. The verifier gives a combined bound of .999599052057 on the prime shift. The comparison scales only the displayed ideal whole-mark sieve allowances. It omits additional analytic and rounding allowances from an arithmetic proof.

## Limits and reproduction

The witness compares whole-bin tests at total log size one. It does not match each separately prescribed prime divisor, every finer subdivision, products of arbitrary marks on multiple partners or the joint congruences of the original integer. In particular it supplies no counterexample to prime separation for G41. The failure concerns inference from this restricted collection of estimates.

Run from the research checkout in the verified offline worker. The first command checks the full certificate independently of any optimization. The second reruns the optional floating search that suggested the integer data.

    bash g41/wide.sh - <g41/direct/model/calibrate.py | cmp - g41/direct/model/checked.txt
    bash g41/wide.sh - <g41/direct/model/fit.py | cmp - g41/direct/model/witness.json

## Effect on the new separation tests

Fix $T=35.083426$ in this model. Its mass is one and $H=T$. Use the definitions of [the signed calculation](../Coupled.md) and [the composite pair tests](../Pairs.md) on the states just constructed, with every score set to zero on the inactive state. The first and second moment bounds on a single label still apply because its distribution on the profiles is $dW$ with total log size one. The ordered pair factor is $1-11/k$.

For the signed term, the complete-cycle contribution in [the arithmetic check](../checks/coupled.txt) bounds the sum of the 150 coefficients times their reference masses. The same logarithmic enclosures contain $Nl/z$. Each mark deviation is at most a quarter of its full one-root envelope, even before averaging over subdivisions. Here the reference is the **whole** mark with the corresponding direction's error integrated over the cells. This uses the minimum error over the cells as a lower bound on that integral after division by the reference mass. The model imposes no restriction on how the deviation is distributed within a bin. The composite negative part has conditional cost at most $11/3$ times its unconditional cost. Hence
\[
 \frac{J+\operatorname{off}(F)}H
 \le 1+\frac{T}{11}\left(3.625637796248+\frac{.325387223689}4+
                         \frac{11}3(.042422055552)\right)<13.32.
\]
The exact $J/H$ above exceeds 12.694. Their difference, divided by the appropriate lower bound on $M_F/H$, gives $\operatorname{off}(F)/M_F<.26$ for both scores. Substituting these bounds in the elementary square and integer penalty of [Pairs](../Pairs.md) gives $11W_F/M_F^2>1.14$ and $d_F>1.14$ for both scores. Thus these 150 conditional mark bounds and the single-label masses alone cannot give the proposed sufficient inequalities. The model need not realize the G41 long-polynomial moments. This argument uses its actual count second moment.

[The arithmetic](consequences.py) uses the numbers in the preceding two certificates. The [output](consequences.txt) checks the rational propagation. Reproduce it after the preceding comparisons.

    bash g41/wide.sh - <g41/direct/model/consequences.py | cmp - g41/direct/model/consequences.txt
