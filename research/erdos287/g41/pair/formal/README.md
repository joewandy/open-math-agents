# Ordered composite pairs in Lean

**The pair estimate is an open assumption.** Lean proves the identities, the normalization changes and conditional routes from pair bounds to prime separation at a common integer and the G41 gap.

## Original weighted sum

[PairProduct.lean](PairProduct.lean) uses the [signed test](../../direct/Coupled.md) as a function $A$ of an integer. Set $v=\log X$. Its two components $F_2,F_3$ are $\max(A,0)$ on squarefree values with respectively two and three distinct prime factors, every factor satisfying $\log p>(4/65)v$. Both components are zero elsewhere. Their sum is $F=F_{23}$. The theorem `test` proves the pointwise requirements of the earlier signed argument assuming $A=1$ on primes, using the documented extension outside the sample. The weights of the [150 marks](../../direct/checks/marks.json) and the analytic estimates for that score are external to this algebra.

Write $\langle f\rangle=\sum_n wP(n)^2 f(n)$ with $w=1/(N_0I^k)$ on the original G41 sample. For label set $L_g$ of group $g$, define $f_g(n)=\sum_{i\in L_g}F(T_i(n))$ and $M_F=\langle\sum_g f_g\rangle$. The Lean function `cross` evaluates

$$
 W(F,G)=\left\langle\sum_{g=0}^{10}\sum_{i\in L_g}
         \sum_{j\in L_g\setminus\{i\}} F(T_i(n))G(T_j(n))\right\rangle .
$$

Only the label $i$ is removed from the inner sum. Both orders of a pair occur. Write $W_F=W(F,F)$. The formal calculation proves
$$
 U_2=\left\langle\sum_g f_g^2\right\rangle=M_{F^2}+W_F,\qquad
 W_{F_{23}}=W_{F_2}+2W(F_2,F_3)+W_{F_3}.
$$
For any signed function $G$, it also proves the pointwise expansion and its sum
$$
 W_F=W(F,G)+W(G,F)-W_G+W_{F-G}=2W(F,G)-W_G+W_{F-G}.
$$
No sign is assumed for $W_{F-G}$. A diagonal-free sum of products of signed values can be negative.

## Two routes to separation

[PairBounds.lean](PairBounds.lean) separates the target from a weaker sufficient condition. Write $H$ for the weighted mass of all prime hits and $T$ for its predicted value. The numerical hypotheses are those of [the composite tests](../../direct/Pairs.md).

| Quantity | Hypothesis |
|---|---:|
| $T$ | $35.0834257\le T\le35.0834264$ |
| $H$ | $0.99999T\le H\le1.00001T$ |
| $M_F$ | $2.44073H\le M_F\le2.444032H$ |
| $M_{F^2}$ | $M_{F^2}\le1.89512H$ |

Under these assumptions the implications are

$$
11W_F\le6.42169T^2
\quad\Longrightarrow\quad
\underbrace{11W_F\le1.078M_F^2}_{\text{Target}}
\quad\Longrightarrow\quad
\underbrace{11W_F\le6.44T^2}_{\text{RateGoal}}
\quad\Longrightarrow\quad U_2\le22.445H .
$$

The first implication uses the lower bounds on $M_F$ and $H$. The second uses their upper bounds and nonnegativity. The third uses the diagonal bound, the upper rate and the lower hit bound. These comparisons do not divide by the total weight again or apply a finite group-size adjustment. The theorem `different_costs` illustrates why the scalar inequalities alone cannot reverse the middle arrow. It supplies no counterexample on the actual integers.

[PairSample.lean](PairSample.lean) specializes to G41's `Main.Data`. The theorem `common` gives the progression, original interval, identical group, distinct labels and the exact equality $c_iT_i(n)+h_j=c_jT_j(n)+h_i$ for both labels in each summand. Theorem `hit_upper` sums the single-label estimates. Theorems `gap_rate` and `gap_target` each use the [composite second moment](../../direct/formal/CompositeMoment.lean), including the signed costs $3.95103$ and $0.179023$, and the projection moments from the harmonic and single-prime hypotheses. Of those two, only `gap_target` needs the additional ceiling on $M_F$ and the conversion through the upper bound on $H$. Neither theorem asserts that those inputs or the required pair bound have been proved for the original progression.

## A separate criterion using a projected square

[PairGain.lean](PairGain.lean) keeps an arbitrary function $G(n,g)$ at every sampled integer and every group. Define $y=P(n)(0.75C_g+f_g-10.18)$ and

$$
 L=\sum_n w\sum_{g=0}^{10}(2yG-G^2).
$$

The weight here is $w$. The factor $P(n)$ already occurs in $y$. The identity $y^2=(y-G)^2+2yG-G^2$ improves the earlier composite lower bound by $L$. The identity holds for any fixed choice of $G$. Its contribution is useful when a positive lower bound on $L$ is available.

The theorem `gain_of_moments` proves $L\ge2.23H$ if $H\le1.00001T$, $T\ge0$ and the four estimates below hold for that same $G$. Each sum includes all nodes and all eleven groups.

| Sum | Hypothesis |
|---|---:|
| $\sum wPC_gG$ | $\ge0.8860T$ |
| $\sum wPf_gG$ | $\ge1.5760T$ |
| $\sum wPG$ | $\le0.00001T$ |
| $\sum wG^2$ | $\le2.2406T$ |

With this gain, the signed estimates, the original projection moments and the composite mass floor, failure of separation implies $U_2>24.55198948H$. Consequently $11W_F\le7.1T^2$ suffices with the stated diagonal bound. Alternatively $11W_F\le1.188M_F^2$ suffices using the mass and hit ceilings, since $1.188(2.444032\cdot1.00001)^2<7.1$. The two G41 gap readouts are `gap_gain_rate` and `gap_gain_ratio`.

These are conditional alternatives. The new comparisons require the additional gain. Neither implies the original target of $1.078$ from these constants alone. This module does not supply an analytic estimate for $G$ or the ordered pair sum.

## Reproduction

Run from the research checkout using the pinned non-root offline Lean worker.

    bash g41/pair/formal/check.sh | cmp - g41/pair/formal/checked.txt

The script checks the original manifest and compiles the required project sources from scratch with Lean 4.33.1 and the pinned Mathlib binaries. [PairAudit.lean](PairAudit.lean) checks declaration dependencies for the ordered sum, algebra and all four gap readouts. It verifies that the ordered-pair identities and scores use no prime-count function, that the original rate route never calls the target conversion, and that the new projected-square routes use the strengthened lower bound. It rejects the old pair, spectral and loaded single-prime routes and axioms beyond `Classical.choice`, `propext` and `Quot.sound`. The check does not replay the entire imported Mathlib kernel.
