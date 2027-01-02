# Direct prime separation in Lean

**The implications are proved. The bound on the simultaneous integers remains open.** Each theorem retains all labels of the same weighted sample. The estimates on signed sums are explicit assumptions wherever they are used.

## The switched equation

[Switching.lean](Switching.lean) uses the nonnegative score $F$ and remainder $R$ of [Bridge](../../alternate/score/Bridge.lean). At each node $n$ let $C_g$ be the prime count in group $g$, $F_g$ its sum of scores and $I_i$ the indicator of primality of $T_i(n)$. Brackets denote the sum with the original weights $w P(n)^2$. In the notation of [Switch §6](../../bias/Switch.md), $H=\langle\sum C_g\rangle$, $J=\langle\sum C_g^2\rangle$ and $a=a_*$ is the common centering coefficient.

The Lean function `mixed` computes $\langle\sum_i(C_{g_i}-I_i-a)f(T_i)\rangle$. It returns an **unnormalized** number. The remainder vanishes on primes, so its mixed term uses $C_g-a$ times the sum of remainders in group $g$. The function `B` retains four through 106 factors and excludes four factors with largest prime at least $X^{0.462}$. The function `allB` includes those excluded cases as well.

The exact expansion retains the nonnegative contribution $S=\langle\sum C_g(F_g-C_g)\rangle$ from composite scores in groups with prime hits.

$$
 J+S=H+a\langle\sum F_g\rangle+
 \operatorname{mixed}(F-R)+\operatorname{mixed}(R_{\ge107})+\mathrm{allB}.
$$

The short term here is defined by subtraction. Identifying it with a short divisor polynomial on the actual progression and proving all the estimates in `SwitchBounds` remain analytic work. The component assumptions are upper bounds on signed sums, including the centering subtraction. With the original coarser inputs, `budget` proves $J+S<9.43141 H+\mathrm B$.

## Which bounds suffice

[DirectTest.lean](DirectTest.lean) proves $J-D_{11}<23H-396\langle1\rangle$ exactly when the weighted number of occupied groups exceeds $3\langle1\rangle$. The correction $D_{11}$ sums $(C_g-11)(C_g-12)$ over occupied groups only. The inequality forces two occupied groups at distance three through eight at one argument. The stronger payment conclusion requires $J-D_{11}\le 11.648H$.

The projection test separately requires three estimates on the second polynomial from G41 equation (14). For any threshold $r$ with $3(0.99999)r\le0.99992T+0.47397$, the estimate $J<rH$ suffices under these hypotheses, $T\ge35$, $H\ge0.99999T$ and $\langle1\rangle\le1.00001$. This is `flexible`. It does not use an upper bound on $H$ or any switching assumption.

| Sufficient upper bound | Original inputs on $\mathrm B$ | Sharper inputs on $\mathrm B$ | Sharper inputs on $\mathrm{allB}$ |
|---|---:|---:|---:|
| Projection, subtract $S$ then divide by $H$ | 2.38 | 2.43062 | 2.90635 |
| Direct separation, subtract $S+D_{11}$ then divide by $H$ | 2.25 | 2.29137 | 2.767095 |
| Payment, subtract $S+D_{11}$ then divide by $H$ | 2.21 | 2.22698 | 2.702702 |

These thresholds are sufficient. They do not measure the remaining terms. Setting aside the subtraction of $S$ gives a stronger hypothesis that also suffices.

[TightRate.lean](TightRate.lean) proves $35.0834257<T<35.0834264$ from the original harmonic hypotheses. For $k=11\cdot 2^{4079}$ it bounds $\log k$ by applying $1-1/x\le\log x\le x-1$ to $x=11^{37}/2^{128}$. For $q=1/k+(\log k-19)/(10^{14}\cdot0.01249)$ it applies the same inequalities to $2^{316}q^{11}$ at rational endpoints. This is independent of the more precise rational enclosure in the companion [projection check](../projection/check.py).

[TightTest.lean](TightTest.lean) checks the sharper columns. It assumes the tail bound $5.221\cdot0.0000245 T^2/11$ and, only for the middle column, the four-factor bound $(3.221\cdot0.04468+1.0002\cdot0.00524)T^2/11$. These are the respective unrounded estimates before replacing $T$ by a global upper bound. The coarser rounded hypotheses alone do not establish the sharper conclusions.

[DirectGap.lean](DirectGap.lean) applies the refined rate to the original sample. The theorem `actual_by_J` uses only the harmonic and single-prime inputs and $J<11.851648 H$ at a maximum at or above the G41 cutoff. Alternatively, `Certificate` requires the sharper switching inputs and one of the two separation tests on $\mathrm{allB}$. A certificate implies the required omitted pair and the gap. A certificate at each of the prescribed grid points implies the reduction of Sloan's H2 to the range below the G41 cutoff. This supplies no such certificates and settles no claim about the lower range.

## Retaining the correction in the projection test

[Dispersion.lean](Dispersion.lean) proves the identity and signs of [the two corrections](../projection/README.md). Write $C=\sum_g C_g$ and $Q$ for the second polynomial. Define

$$
 E=J-\langle C^2\rangle/3,\qquad L_Q=\sum_n w(P(n)C(n)-TP(n)-Q(n))^2 .
$$

If separation fails then $E\ge0$. The square $L_Q$ is always nonnegative. The theorem `projected_floor` gives $J-E-L_Q/3\ge rH$ from the projection and mass assumptions alone for the same $r$ as `flexible`. Thus the corrected upper test is useful **under failure of separation**. It may subtract $E+L_Q/3$ in the sharper projection row. The count correction $D_{11}$ already enters $E$ through `dispersion_identity` and cannot be deducted a second time. The full terms here depend on the unknown prime counts.

## Another signed score

[SignedTest.lean](SignedTest.lean) accepts any score $A$ with value one on primes, with $A^-=\max(-A,0)$. Let $0\le F\le\max(A,0)$ vanish on primes. Here $F$ is a composite contribution, distinct from the earlier score of Bridge. Let $\operatorname{off}(f)=\langle\sum_i(C_{g_i}-I_i)f(T_i)\rangle$. Then

$$
 J\le H+\operatorname{off}(A)+\operatorname{off}(A^-)-\operatorname{off}(F).
$$

The pointwise argument uses $C_{g_i}-I_i\ge0$ for each label of its group. A score only specified on the sampled integers can be extended elsewhere by setting $A=1$ and $F=0$. Under the respective upper bounds $3.95103T^2/11$ and $0.179023T^2/11$ for the first two sums, plus the tighter rate, mass and prime bounds above, Lean gives $J\le14.17254H$ and $O\ge0.0706069H$. The latter uses $D_{14}\ge0$.

Either of the following estimates would force separation.

* With projection, $\operatorname{off}(F)\ge0.728T^2/11$ suffices. Under failure of separation, $E+L_Q/3$ can be added to the left.
* Without projection, $\operatorname{off}(F)+D_{11}\ge0.772T^2/11$ suffices. This includes the stronger bound with $0.780$ on the right.

The calculation does not establish these signed-sum bounds on the actual progression. The additive inequality `switched` and the generic conversion `price_to_J` do not depend on the particular constants.

## Using composite mass alone in the last estimate

[Composite.lean](Composite.lean) uses the same $A,F$ and the same two signed price hypotheses as [SignedTest.lean](SignedTest.lean). The projection route suffices if the mass of $F$ is at least $2.44073H$ and $\operatorname{off}(F)$ is at least $0.952$ times this mass. Alternatively, the corresponding pair $2.66619$ and $0.871$ suffices. These implications say nothing about which particular scores meet the hypotheses.

The occupancy route uses only the composite score in its remaining test. Let $f_g=\sum_{i:g_i=g} F(T_i)$, and define
$$
  d_F=\frac1{11}\left\langle\sum_g(6-f_g)_+\right\rangle,\quad
  p(f)=\max(0,69-13f,68-12f,65-11f,60-10f).
$$
Because $F$ vanishes on primes, $\operatorname{off}(F)=\langle\sum_g C_g f_g\rangle$. For integer $c\ge0$ and real $f\ge0$ we have
$$
  c^2+cf\ge26c-100\,1_{c>0}-p(f),\qquad p(f)\le11.5(6-f)_+ .
$$
Counts of 13, 12, 11 and 10 give the four affine terms. At $c=10$ and $f=5.5$ the required penalty is 5. The first three terms alone would give only 4.5. Summation yields
$$
  J+\operatorname{off}(F)\ge26H-100O-\left\langle\sum_g p(f_g)\right\rangle
  \ge26H-100O-126.5d_F .
$$
The upper bound $J+\operatorname{off}(F)\le14.17254H$ and the mass hypotheses imply separation if the weighted sum of penalties is at most $114.94$. The simpler condition $d_F\le0.908$ also suffices. Neither test requires projection. In each case the open estimate contains no prime count, and the inputs to the earlier price bounds still involve primes.

## A second moment of composite scores

[CompositeMoment.lean](CompositeMoment.lean) defines $U_2=\langle\sum_g f_g^2\rangle$. The calculation includes all eleven groups and each group total is squared **before** averaging. For every $\theta,\lambda\in\mathbb R$, the weighted sum of $(\theta C_g+f_g-\lambda)^2$ is nonnegative, so
$$
U_2\ge (2\theta-\theta^2)J-2\theta(J+\operatorname{off}(F))
 +2\lambda\theta H+2\lambda\langle\sum_g f_g\rangle-11\lambda^2\langle1\rangle.
$$
Under the signed price and projection hypotheses, failure of separation would give $J\ge11.851648H$ and $J+\operatorname{off}(F)\le14.17254H$. Each row below then suffices for separation.

| Lower bound on the composite mass | Upper bound on $U_2$ | $\theta$ | $\lambda$ |
|---:|---:|---:|---:|
| $2.44073H$ | $22.445H$ | 0.63 | 9.79 |
| $2.66619H$ | $27.084H$ | 0.71 | 10.77 |

The audit checks that $U_2$ contains no prime-count function. The definition uses the actual sample and its original weights. Both moment bounds in each row are hypotheses about the same score. These tests require no additional lower bound on $\operatorname{off}(F)$.

## Reproduction

From the research checkout with the pinned Lean worker provisioned, run

    bash g41/direct/formal/check.sh | cmp - g41/direct/formal/checked.txt

The script checks the 93 original source hashes, compiles the required closure in a new non-root offline worker with Lean 4.33.1 and runs [DirectAudit.lean](DirectAudit.lean). The declaration audit checks for the intended dependencies, rejects the old pair and external routes, and allows only `propext`, `Classical.choice` and `Quot.sound` as axioms. The occupancy-only tests also reject the long-polynomial inputs, and the moment-only tests reject the switched remainder. Imported Mathlib binaries are pinned. This is a source build of the project closure without a kernel replay of all Mathlib.

In development, the first projection calculation used an unqualified name for the rate and mismatched two presentations of the same sum. The first harmonic proof also exceeded the arithmetic simplifier's default power range. Qualifying the name, rewriting the sum and factoring $2^{316}$ as $(2^{158})^2$ resolved these issues. A temporary cache export requested an absent optional file type. The clean check starts with no such cache.
