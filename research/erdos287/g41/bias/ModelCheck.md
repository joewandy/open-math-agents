# Testing the new bounds against the same two comparison laws

The switched law in [Compatible](Compatible.md) still exceeds .0433 **even with the aggregate proxy moment bounds and the two priced terms of the last-composite partition**. Its contribution $R$ from two through eight factors in [Pivot (1)](Pivot.md) exceeds .04379. The product law has $R<.025$. This explains a limitation of those bounds together. Neither law keeps the full common argument. These estimates do not decide (1) on the progression.

We check the aggregate inputs of the new reductions, without claiming every intermediate congruence or every individual two-label estimate. In the following calculations use the notation of Compatible and work in its good cells before repair. Write $p'_i=p_{i,z}$ for the prime probability given eligibility in the cell and $l=\sum_{i\ {\rm eligible}}p'_i$ in a group. Then $l$ differs from $\lambda$ in Mask by at most $k e^{-.064 V^{.1}}$. For these inequalities use the bounds of [Partners](Partners.md) and Mask on the original $\lambda$. All errors from replacing rates, exceptional cells and repairing the law are smaller than $10^{-12}$ in the estimates below. Indeed, the counts and sums before taking expectations are bounded by $10^{14}k^2$ for the tests used here, and §1 and §4 of Compatible give exponentially small exceptional mass and total variation. The original mass of any label with a repeated prime above $X^{10^{-8}}$ is negligible by Mask. Ineligible labels with all factors above this cutoff can therefore be ignored in the calculations, since ineligible values are frozen.

## 1. Proxy moments

Use $B_i,G$ of [Proxy](Proxy.md). First take $B_i=0$ on the event $p_*\mid T_i$. The change to $G$ has squared norm at most $(2^{21}/t)^2\cdot 2K/p_*$ since at most one label can be affected. This has negligible cost in both second moments by Cauchy, using the bounds for the modified variables and $\mathcal E C^2<24$. For the modified proxy the one-label transfer in the good cells gives
\[
              0<\int B_i\,dW_{i,z}<.96753,\qquad
              \left|\int B_i\,d\Delta_{i,z}\right|<.00081 .
\]
Here the signed perturbation is the one in Comparison §3. Its density differs from $(1-10^{-8})(-1)^{\omega+1}(1-a)$ by less than $10^{-35}$, with $a$ the number of prime factors in the specified band. In [the calculation](checks/proxy.txt) the integral of the proxy times this parity weight before scaling is between .000800512040 and .000800512041. Use the same cut intervals in the good-cell calculation of Compatible §1. The sum of absolute proxy integrals is bounded at a single label by $2^{21}$ times the rough mass, below $2^{21}\cdot12$, so the density correction is harmless.

For two different eligible labels, integrate first over the flag choices and common switch. The conditional means given the flags are affine in $r-1$ when the draws are made at rate $r$. Its mean given those flags is zero and its variance at most one. At $r=1$ the independently assigned flags restore the product mean. The additional contribution for two observables $g_i,g_j$ is bounded in absolute value by
\[
       p'_i p'_j \left|\int g_i\,d\Delta_{i,z}\right|
                   \left|\int g_j\,d\Delta_{j,z}\right|.
\]
Indeed the quadratic term requires two unflagged labels, and that probability cancels the two normalizing denominators in Comparison (2). For a prime indicator the absolute perturbation integral is at most one. Summing over ordered pairs and using $\mathcal E\lambda^2/t^2\le1.00003$ gives the bounds on the off-diagonal parts
\[
 \begin{aligned}
      \mathcal E G^2-v/t
        &\le 1.00003(.96753^2+.00081^2)+10^{-12}<.960252856562,\\
      (\mathcal E CG-.295208)/t
        &\le 1.00003(.96753+.00081)+10^{-12}<1.058761175118 .
 \end{aligned}
\]
The diagonal expressions are exact on integrating since the repaired one-label marginals are unchanged. The same applies to $u,v,r$ in Proxy. The count moment is stronger than needed by [the payment calculation](Separation.md). Thus all the inputs of the formal proxy inequality hold for both laws.

## 2. The two priced pieces

In this section let $N_h$ count **actual** labels with every factor above $X^{h/84}$, including the reservation test. For $h=6$ the good-cell integral of this indicator exceeds $7.86$ in prime units, and the absolute signed perturbation integral is below $.00001$. [The two extra rows](checks/proxy.txt) use the condition that the first bin is absent. Raw log sizes at a shifted endpoint change the result only by the same negligible strips as in Marginal.

A flag has mass less than $.755$ in prime units by Comparison. Conditional on any flag set of size at most four and a fixed switch, each unflagged eligible label survives at $h=6$ with probability at least $(7.86-.755-.00001)p'_i>7p'_i$. Draws are independent at this step of the constructed law.

When $l\ge2$, the probability that all labels other than one specified label fail is at most
\[
         \exp(-7(2-5\cdot 2.1\cdot10^{-8}))<10^{-6}
\]
in this branch, using $p'_i\le2.1\cdot10^{-8}$. Contributions with at least five flags use $r=1$. Omitting the restriction on flags for that branch bounds its total contribution by the unrestricted product rule with failure probability at most
\[
         \exp(-7.8(2-2.1\cdot10^{-8}))<2\cdot10^{-7}.
\]
The same bounds apply to expectations weighted by a specified label's survival at $h=4$, multiplying each failure bound by the **unconditional within-cell** probability of that label surviving at $h=4$. To see this in the first branch, condition on the flags and the switch, bound the other-label failure probability uniformly, then integrate the nonnegative weight and drop the branch restriction. In the second branch integrate using the unrestricted product law. The surviving label has the same marginal in both constructions.

The mass of $l<2$ is below .0000013 by $\mathcal E(\lambda-t/m)^2<1.67\cdot10^{-7}t^2$ in Partners and $t/m>3.18$. In these cells the expected count at $h=4$ is below $2(11.8)$ apart from the negligible frozen exceptions. The unrestricted expected count at $h=4$ is at most $11.8t$ up to those same errors. These estimates give
\[
       \mathcal E 1_{N_6=0}<.000003,\qquad
       \mathcal E[1_{N_6=0}N_4]<.00008 .
\]
In particular the first priced term $\mathcal E 1_{N_4=0}$ is below .000003.

If a last composite has at least nine factors, either $N_6=0$ or some label is counted by $W_6$ of Pivot, up to repeats. The expected number of the latter labels is below .000035 by their original marginal. Their good-cell mass per unit prime mass is below .00001068 by Survival §4. By pair domination in Compatible §2,
\[
 \mathcal E\left[N_4\sum_i W_6(i)\right]
 \le .000035+2(1.00003)t^2(.00001068)(11.8)+10^{-12}<.00262.
\]
Consequently the long event has mass below .00004. Its upper charge by the same $.12$ cap as Pivot is below
\[
    .00004+.000214+(.12/3.187)(.00008+.00262)+10^{-12}<.00036.
\]
For the other direction the charge exceeds $-.0065$ by Cauchy using $\mathcal E Z^2<1.03$ from Compatible, valid with room for repair. Here $Z$ is the normalized composite score, equal to $Y/t$ in empty groups.

The repaired lists satisfy the size and disjoint-factor assumptions of the exact pivot partition. Substitute the above bounds and the two excess estimates in [Pivot (2)](Pivot.md) to obtain
\[
             R_{\rm product}<.025,\qquad R_{\rm switched}>.04379 .
\]
[Exact arithmetic](checks/compatible.py) checks the margins. The failure of the inference persists even when requiring both the proxy components and the two priced pivot pieces. A proof using the simultaneous integer can still exploit a stronger restriction on the last product and its partners.
