# A stronger sufficient pair estimate for prime separation

**A ratio of 1.188 suffices under the paper inputs below.** The [previous argument](../../direct/Pairs.md) used 1.078. Both are upper-bound hypotheses on the same statistic. Neither estimate on simultaneous products is proved here. The improvement comes from estimating the discarded square with a second polynomial. Its mixed term uses the distribution of just one complete factorization at a time.

## 1. Keep a piece of the square

Use the notation, hypotheses, progression and normalizations of [Coupled §§1–4](../../direct/Coupled.md) and [Projection](../../direct/projection/README.md). In particular $[u]=\sum_n u(n)/(N_0 I^k)$, $\langle u\rangle=[P^2 u]$, $H$ counts all weighted prime hits, $T=kd$, $d=J_1^2/(\rho VI)$, and $\rho=\varphi(W)/W$. Here $W$ without a subscript denotes the wheel. For $F=F_{23}$ put $f_g=\sum_{i\in g}F(T_i)$ and take $\theta=.75,\ b=10.18$. Let
\[
 R_g=P(\theta C_g+f_g-b),\qquad
 D_G=\left[\sum_g(2 R_gG_g-G_g^2)\right].
\]
For arbitrary real functions $G_g$, summing $(R_g-G_g)^2\ge0$ over all eleven groups, including empty ones, gives
\[
 U_2\ge (2\theta-\theta^2)J-2\theta(J+\operatorname{off}(F))
       +2b\theta H+2b M_F-11b^2m+D_G.
\]
Under failure of separation the projection argument gives $J/H\ge11.851648$, including the exact occupancy correction once. With $(J+\operatorname{off}(F))/H\le14.17254$ the terms before $D_G$ exceed $22.32198948H$. It suffices to have
\[
 \begin{split}
 [P\sum C_gG_g]&\ge.8860T,& [P\sum f_gG_g]&\ge1.5760T,\\
 [P\sum G_g]&\le.00001T,& [\sum G_g^2]&\le2.2406T.                 \tag{1}
 \end{split}
\]
Indeed $D_G\ge2.2401964T\ge2.23H$. Consequently under failure $U_2/H>24.55198948$. Since $U_2=M_{F^2}+W_F$ with $M_{F^2}\le1.89512H$, either one of
\[
              11W_F\le 7.10 T^2,\qquad 11W_F\le 1.188 M_F^2             \tag{2}
\]
now implies separation. The latter implies the former by $M_F\le 2.444032H$ and $H\le1.00001T$. [Lean](../formal/PairGain.lean) checks this implication given the estimates, including (1). The gain needs no division by $P$.

## 2. Choice of row

Use the [G41 row](../../Theorem.md) $Q_l$, replacing the long weight by
$1_{\log m_l>Y_0} a(\log_X m_l)$. Here $a$ is constant on $((j-1)/65,j/65]$, $1\le j\le30$, with values given in order by the following integers divided by 100, and zero beyond.

    319 319 319 319 317 312 307 302 295 287
    276 263 249 234 218 201 184 166 148 131
    115 101 87 74 62 51 40 30 21 13

Call the row sum $Q_l^a$, put $\kappa=J_1/(\rho V)$ and use $G_g=\kappa\sum_{l\in g}Q_l^a$. Write $A(x)=\int_x^\infty a(t)\,dt$ for $x\ge0$. Only this fixed table is needed. $A(0)>.8861538$ and $\int a^2<2.240391$.

The unmarked terms follow from [Projection, ordinary and marked transfers](../../direct/projection/README.md). The long-long diagonal matches with harmonic weight $a^2$, the prime-long diagonal with $a$, and the unmatched rows have zero reference value. The moving exponents including the fixed progression are bounded by $.025+60/65+.00001<.949$ unmarked and $.025+30/65+.00001<.4993$ with one full product or prime. Use the same ordinary prime estimates and [Short (2)](../../bias/Short.md).

Each long weight is a nonnegative combination of interval cutoffs with common lower endpoint $e^{Y_0}$, and coefficient sum $3.19$. Use the earlier $10^{-8}$ error with enlarged upper cutoff $.474$, dropping the lower cutoff for the error terms. Two long slots cost at most $3.19^2$ times this error. In harmonic main terms replacing the lower endpoint by zero costs less than $10^{-12}$ after division by $\rho V$. For the signed prime term the raw change from removing the logarithm is bounded by $k\log(10D)/V$ times $[P^2+\sum G_g^2]$, with $D$ the slope in G41. This is below $10^{-8}T$ by the scale estimates there. The enlarged sums after normalization cost at most $T$ for matched terms or $P$ against an unmarked row and at most $T^2$ for unmatched pairs, before multiplying by the table coefficients. Thus the offset costs less than $.00001T$, and errors in the prime and norm estimates are each below $.00010T$. This proves three entries of (1) on those paper inputs.

## 3. Marking a composite in the same group

For a mark at $j$ and a long slot at $l\ne j$, erase both short slots at $j$ by roughness. Use the full-product calculation of [Coupled §4](../../direct/Coupled.md) with the long slot at $l$ among the moving divisors. [Short (2)](../../bias/Short.md) applies by its proof with two or three slots, the bin cuts for the score and absolute weights at most 8. Each slot exceeds $X^{4/65}$, and splitting a box at one slot leaves at least one further factor of that size. The repeated-factor and nonunit bounds only improve with the higher lower cut. The divisor exponent $16k$ absorbs the selection multiplicities as before. Every selected moving root gives a unit class at $j$. The complete reference is zero because an unmarked long slot cannot match a short one. The enlarged error per term is below $10^{-8}\cdot3.19\cdot 2.445d^2$ plus the negligible distribution error, using the unrestricted mass from [the pair integrals](../../direct/checks/pair.py).

For $l=j$ write the long integer as $m'$. Its local product is exactly
\[
 \prod_{p\mid m'}(1/p-1_{p\mid T_j})
 =\sum_{s\mid m',\,s\mid T_j}\frac{\mu(s)}{m'/s}.
\]
Expand this slot first and put $m'=su$. Only squarefree $s\le X^{30/65}$ with all factors above $X^{4/65}$ occur. They avoid the wheel, reservation and all short slots. Count the residual $T_j/s$ in the class multiplied by $s^{-1}$ modulo the fixed progression times the selected short modulus. The inverse exists. At fixed $s$ the remaining slot rule is symmetric in the residual primes, with the bins of $s$ already known. The proof of [Fixed §§2–4](../../bias/Fixed.md) applies before recombining the short rows, with residual endpoint $x/s$ for $x=\sup J_j$, moving exponent at most $.025$ and at most three residual factors. It excludes repeats and factors already used by $s$. The class permutation preserves the main coefficient $1/\varphi(q)$ for the selected short modulus $q$.

The total absolute coefficient at fixed $q,s$ is bounded by
$1000(1+V)^{2k+1}\tau(F_j^{\rm prog}q)^{16k}$, where $F_j^{\rm prog}=(D/c_j)W$. The extra harmonic factor covers all $u$ and the table, and the other choices are bounded by the two-row expansion in Projection. Use Fixed (4), with its divisor weight enlarged as in Short (2). The discrepancy retains the factor $x/s$. Summing it uses $\sum_{s\le X^{30/65}}1/s\le1+V$. As in Projection the total normalized error is below $\exp(-.1V^{.1})$ even after the label sums. This step precedes approximation of the signed main terms.

In the complete residue main term at fixed $s,u$, leave the short slots and all coprimality restrictions in place. The reference has one short blank with factor $J_1$ and $k-1$ matched slots with factors $I$. There is no second short blank at $j$. The long slot now contributes
\[
 L_s=\sum_{\substack{(u,W')=1\\ \log(su)>Y_0}}
        a(\log_X(su))/u .
\]
For factorization use the positive enlarged slot sums of Projection with long upper majorant $3.19\cdot 1_{u\le X^{.474}}$. Errors at ordinary primes, repeated primes in $u$ or shared primes between $u$ and short slots, and ordinary product cuts have the same $10^{-8}$ bound there. A prime of $s$ in $u$ costs in addition at most $3/X^{4/65}$ of the enlarged harmonic bound by summing over multiples. The lower cutoff on $su$ is dropped only on the errors. The bound is absolute relative to the enlarged sums, so it works even for $s$ near the last breakpoint. The harmonic calculation of Projection gives
$|L_s/(\rho V)-A(\log_X s)|<10^{-12}$
uniformly by summing the cutoff differences, including the interval of length at most $10^{-14}$ omitted at the bottom.

Stop the distribution estimate at the unrestricted integer count as in Short. On summing over $s$ this is exactly a divisor weight on the unrestricted full product $t$, since the residual is counted in $J_j/s$. Each $t$ appears at most eight times. Including $\kappa$, the marked density $1/(\rho V)$ and the short reference $J_1/I$, replacing $L_s$ by $\rho V A(\log_X s)$ gives the factor $d$ times the unrestricted mass measured in units of $|J_j|/V$. Thus use the density of Fixed (2) with the weight
\[
 F(t) w(t),\qquad w(t)=\sum_{s\mid t}\mu(s) A(\log_X s).
\]
The unweighted positive $F$ mass in these units is below 2.445 by the same integral as in Coupled. The total cost of the preceding reference errors in units of $T$ is bounded by
$2\cdot10^{-8}\cdot3.19\cdot2.445(8+T)<.00001$.

To pass to the integral, split each prime bin further at mesh at most $10^{-12}$. On a box the variation of $w$ is at most $8\cdot3.19\cdot3\cdot10^{-12}$. Apply the unrestricted replacement in Fixed §3 to each box separately, so the bounded number of cuts in that proof is sufficient. Even $10^{39}$ boxes, with weight at most 64, fit the exponential saving there. At $\xi=\log_X t\in[1,1+10^{-30}]$, moving to $\xi=1$ changes only the last coordinate and strips of thickness at most $10^{-30}$ at its grid boundaries in the original bins. The density on the valid region is bounded by $17^3$, its last derivative by $17^4$ and $w$ has Lipschitz constant at most 26 in this variable. Each strip has volume at most $10^{-30}$ by fixing the other coordinates except one. The cost is below $10^{-18}$ even allowing 66 boundaries per length. All errors in the mixed moment together fit $.00010T$.

## 4. Exact lower integration

Use the sorted bins of Coupled with $r=2,3$, writing $x_i=(b_i+u_i)/65$, $j=65-\sum b_i$. At total one the nonzero-volume slices have $1\le j<r$. They are a simplex or its reflection, with $r$ vertices $v$ in the scaled coordinates $b_i+u_i$. Write $B$ for the product of factorials of the bin multiplicities. Within each simplex the signed weight is affine,
\[
 w=A(0)-\sum_i A(x_i)+1_{r=3}\sum_i A(1-x_i).
\]
For two factors the pair divisor has size one in log units and vanishes. An early exploratory calculation accidentally counted the singleton terms again as complements for two factors. The checker includes complements only for triples.

Integrate each vertex value of $w$ times its barycentric coordinate. This coordinate has mean $1/r$ and its weighted centroid is $(v+\sum v')/(r+1)$ by integrating the linear and quadratic monomials on the simplex. At the centroid the convex density $1/\prod_i(b_i+u_i)$ gives a lower mean by Jensen. The affine interpolant of its vertex values evaluated at that centroid gives an upper mean. Choose the endpoint by the sign of $w(v)$. For each vertex the multiplier is $65F/(B r!)$ including the slice volume $1/(r-1)!$ and mean $1/r$.

[The rational sum](bound.txt) gives lower bounds 1.230566709 and .345688790 for the two lengths. Their sum exceeds 1.57625549 and leaves the stated margin after the transfer errors. These are paper estimates for the actual mixed moments, subject to review of the analytic inputs. The simultaneous pair estimate (2) is still missing.

    bash g41/wide.sh - <g41/pair/projection/bound.py | cmp - g41/pair/projection/bound.txt
