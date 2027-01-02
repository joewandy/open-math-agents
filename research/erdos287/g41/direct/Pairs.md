# Tests involving only composite partners

[The signed calculation](Coupled.md) bounds $J+\operatorname{off}(F)$ by $14.17254 H$. Here $J$ counts squared prime counts within groups, $H$ counts all weighted prime hits and $F$ is one of two nonnegative scores vanishing on primes. Write $f_g=\sum_{i:g_i=g}F(T_i)$ and $M_F=\langle\sum_g f_g\rangle$. All brackets use the original weights on the same integer, including all eleven groups. For each weighted composite label, $C_{g_i}$ counts the primes in its group, so
\[
 \operatorname{off}(F)=\langle\sum_g C_g f_g\rangle .
\]
With [projection](projection/README.md), failure of separation would force $J/H\ge11.851648$. Consequently $\operatorname{off}(F)/M_F\ge.952$ suffices using $F_{23}$, whose mass is at least $2.44073H$. For $F_{\rm all}$ the corresponding values are .871 and $2.66619H$. In the first test the partner has exactly two or three prime factors, even though [the original switch](../bias/Switch.md) involved up to 106 factors. The high factor counts were priced when proving the signed estimate.

## Removing the prime count from the remaining test

Consider
\[
 U_2=\langle\sum_g f_g^2\rangle,\qquad
 W_F=\left\langle\sum_g\sum_{\substack{i\ne j\\g_i=g_j=g}}F(T_i)F(T_j)\right\rangle .
\]
$W_F$ contains both orders. The diagonal is $M_{F^2}=U_2-W_F$. Summing $(\theta C_g+f_g-\lambda)^2\ge0$ over all groups and arguments gives
\[
 U_2\ge (2\theta-\theta^2)J -2\theta(J+\operatorname{off}(F))
       +2\lambda\theta H+2\lambda M_F-11\lambda^2m.
\]
Use the following constants. Each entry in the last three columns is a **separate sufficient upper bound** for separation with the specified row's inputs.

| score | $(\theta,\lambda)$ | $M_F/H$ lower | $M_{F^2}/H$ upper | $U_2/H$ goal | $11W_F/T^2$ goal | $11W_F/M_F^2$ goal |
|---|---|---:|---:|---:|---:|---:|
| Two or three factors | $(.63,9.79)$ | 2.44073 | 1.89512 | 22.445 | 6.44 | 1.078 |
| Two through sixteen | $(.71,10.77)$ | 2.66619 | 2.001151 | 27.084 | 7.86 | 1.101 |

[The formal proof](formal/CompositeMoment.lean) handles the $U_2/H$ column with the mass floors as hypotheses. [The directed check](checks/pair.py) integrates the diagonal and the mass using the upper vertex formula of [§4](Coupled.md), with $10^{-8}$ extra per prime hit for the transfer and the change in $1/\xi$. This is **per $H$**, because [Fixed (3)](../bias/Fixed.md) uses the actual prime mass of each label. For $F^2$ the scaling by $2^{32}$ still leaves error below $10^{-8}$. The mass ceilings are 2.444032 and 2.671807 per hit. For the last column use $H\le1.00001T$ as well. For example
\[
 1.078(2.444032\cdot1.00001)^2<6.44,\qquad
 1.89512+\frac{6.44(35.0834264)^2}{11\cdot.99999\cdot35.0834257}<22.445.
\]
[Full rational outputs](checks/pair.txt) use the unrounded ceilings. The reference $M_F^2/11$ is a scale for comparison. No independence, probability normalization by $m$, correction for a finite group size, or estimate for a pair of products is built into it.

The needed sum for the first row ranges over two squarefree products, each of two or three primes greater than $X^{4/65}$, scored using [the fixed table](checks/marks.json). The prime count is absent from this sum. It is essential to keep
\[
 c_i\prod_{a=1}^r p_a - c_j\prod_{b=1}^s q_b=h_i-h_j,\qquad r,s\in\{2,3\}
\]
and the original progression range and weight $P(n)^2$. The available transfer for one product at a time does not bound this simultaneous sum.

## A limitation of putting an upper bound on just one partner

Suppose we keep label $i$ with its full $F_{23}$ weight and dominate $F_{23}$ at $j$ by a nonnegative function of survival and the original 150 marks alone. Such a majorant valid for every factor profile must pay at least one at a prime. A two-factor profile in bins $(32,32)$ is allowed and has score one. It has the same 150 mark values as a prime. Thus the unconditional mass of the majorant is at least $M_F+H$. Even granting exact factorization of its distinct-label expectation for this calculation, the marginal multiplication cost in units of $T^2/11$ would approach at least $2.44073(1+2.44073)(.99999)^2>8.39$ with equal labels. The single-label bounds above are uniform in the label in units of its own prime mass. In particular for the uniform comparison with identical marginals, deleting the diagonal multiplies the calculation by $1-11/k$, which still leaves more than 8.39. This example diagnoses that estimate. It gives no lower bound on $W_F$ for the actual sample.

The [exploratory optimization](Search.md) also allowed marks outside the chosen 150. Its upper costs were too large. A useful improvement would need information distinguishing the two full products jointly or retaining cancellations lost by such pointwise domination.

## Alternative using the exact integer counts

There is a test independent of the projection inputs. Set $d_F=\langle\sum_g(6-f_g)_+\rangle/11$. For each integer count $c\ge0$ and $f\ge0$,
\[
 c^2+cf\ge26c-100\,1_{c>0}-p(f),\quad
 p(f)=\max(0,69-13f,68-12f,65-11f,60-10f)\le11.5(6-f)_+.
\]
The four lines are the values at counts 13, 12, 11 and 10. For $f\ge6$ the penalty vanishes and for smaller $f$ these include a maximizing positive count. If separation fails, $O\le3m$, so $J+\operatorname{off}(F)\ge26H-300m-126.5d_F$. This contradicts the signed estimate if $d_F\le.908$. [Lean](formal/Composite.lean) also permits the sharper unnormalized bound $\langle\sum_g p(f_g)\rangle\le114.94$. Each is open. Even when $M_F$ is large, scores could concentrate in groups with few prime hits. The [continuous comparison](model/README.md) illustrates this limitation.
