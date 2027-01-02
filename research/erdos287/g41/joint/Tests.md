# Testing the G41b contrast

[The contrast](README.md#3-a-test-comparing-the-same-group-with-distant-groups) handles the earlier shared-sign example even with adversarial dependence of the signs. A second example shows that the numerical inequalities on their own leave room for confinement. Neither construction consists of simultaneous values of the prescribed linear forms.

## 1. The signed comparison that exceeded 1.1938

Use the [perturbed parity law](../pair/signed/README.md#4-a-stronger-test-of-the-new-threshold) including its cell transfers, eligibility mask, exceptional set and repair. Allow the fair signs of the eleven groups to have any joint distribution given the frozen data. Within this family draws at distinct labels are still independent given the signs and frozen data before repair. Fair marginals retain the individual laws. The two-label density ratio is still at most two because the linear terms cancel and the product of signed densities has magnitude at most one. Thus the same repair allowance applies. None of these sampling rules is an arithmetic assertion.

Use $\mathcal E x=\langle\sum_g x_g\rangle/11$, $t=H/11$ and the frozen group probability sums $\lambda_g$ of [section 3](../pair/signed/README.md#3-size-and-direction-of-the-effect). Their mean is $t$ and $\mathcal E\lambda^2\le1.00003t^2$. Hence $v=\mathcal E(\lambda-t/m)^2/t^2\le1.00003-1/1.00001<.00633^2$. Replace the cell probabilities by the mask probabilities with a negligible error as there. Extend the good-cell coefficient bounds to bad cells arbitrarily, then charge the entire difference to the exceptional mass. Use $10^{-8}t^2$ for these changes together with repair in the contrast. This is ample by the exponential bounds in that calculation, even summing both shifts and the same-group term. For the upper estimate add the nonnegative diagonal of the product of conditional means at distance zero.

Write $L_g+\sigma_g S_g$ for the group conditional mean, with sign $\sigma_g$. The coefficient of each summand of $\lambda_g$ in $L_g$ lies in $[l,u]=[2.44074,2.444032]$. The absolute coefficient in $S_g$ is at most $s=1.08551$. For the latter, [the exact check](tests/sign.py) sums the same two- and three-slot slices as [the earlier lower bound](../pair/signed/envelope.py), taking the larger signed endpoint instead of the smaller one. The earlier lower and new upper bounds ensure the sign and magnitude. The allowance $10^{-7}$ covers changes in total size, transfer and density correction.

For $\nu=2.4424$, $|L_g-\nu\lambda_g|\le .00167\lambda_g$. Centering first at the constant $\nu t/m$ gives an upper bound on the centered squared norm of $L$ in units of $t^2$,
\[
 V_L=2\nu^2 v+2(.00167)^2(1.00003)<.00049 .
\]
For the statistic at zero minus $\beta$ times the weighted far statistic, Cauchy on each centered shifted product bounds the contribution of the means by $t^2((1-\beta)u^2/.99999+(1+\beta)V_L)$ for $0\le\beta\le1$.

For the signed contribution let $Y_g=\sigma_g S_g$. Always $|Y_g|\le s\lambda_g$. The sum over far edges is affine in each component separately and has its minimum at an endpoint in each coordinate. Set $Y_g=s\lambda_g\epsilon_g$ there with $\epsilon_g\in\{-1,1\}$. For each triple $g,g+3,g+6$ the three products of signs sum to at least $-1$. Averaging these triangles uses exactly twice distance three and once distance five. With $\lambda$ replaced by $t/m$ the signed far statistic is therefore at least $-s^2 t^2/(3m)$. Expanding the two deviations and applying Cauchy to their absolute values costs at most $s^2t^2(2\sqrt{v/m}+v)$. This works even when the signs depend on the mask.

Since $M_F/H\ge l$,
\[
 R_0-\beta\bar R\le
 \frac{(1-\beta)u^2/.99999+(1+\beta)V_L+
 s^2(1.00003+\beta(1/(3m)+2\sqrt{v/m}+v))+10^{-8}}{l^2}.
\]
[For $\beta=.84$](tests/sign.txt) the right side is below .41589, inside the sufficient .4204 threshold. For independent group signs the far signed term vanishes and the upper bound is .35839. This result gives no general comparison principle between these draws and the arithmetic progression.

## 2. Confinement consistent with the new pair estimates

Test joint compatibility of [the shift inequalities](shift/README.md), aggregate projected moments, signed budgets, previous same-group ceiling and no-separation geometry. Take total mass one, $P=1$, $T=H=35.083426$, $t=T/11$, $p=3/11$ and $\lambda=t/p$. Choose a uniform cyclic triple. Conditional on the triple use independent draws across groups as described below. Finally permute the $N=2^{4079}$ labels of each group uniformly and independently. Each label carries abstract numbers, with no assertion about actual factors.

* In an active group draw $C=8$ or $16$ with mean $\lambda$ and variance $v=(\lambda-8)(16-\lambda)$. Set $G=.66(C-\lambda)$. Put one prime indicator at each of $C$ distinct labels and a total score $k=1.102$ at a different single label. Here $k$ denotes a score value. Put negative part .56 on a further unused label.
* Elsewhere $C=0$. Set $b=(2.442t-pk)/(1-p)$. With equal probabilities choose $(f,G)=(b\pm2.665,\pm2.6)$ with the same sign. Set $\alpha=(1.89t-pk^2)/((1-p)b)$. Distribute $f$ uniformly over either one or twenty labels, with mixing probability chosen to give conditional expected sum of squares $\alpha f$. This is possible since $f/20<\alpha<f$. On four unused labels put the extra total $e=(2.67-2.442)t/(1-p)$ split equally.
* Take $F$ to be just the stated scores $k$ and $f$ after distribution. Include the extra total in $F_{\rm all}$ only. The abstract signed score is the prime indicator plus $F_{\rm all}$ minus the negative part. All these allocations have disjoint supports in each group.

The mean of $G$ conditional on membership in the triple is zero. Thus the nonzero shifts of all three projected products vanish. At zero their values divided by $T$ are $(1-p)2.665\cdot2.6/t$, $p v\cdot.66/t$ and $(p v\cdot.66^2+(1-p)2.6^2)/t$ for $u_0,v_0,n_0$ respectively. Their required inequalities hold. Also $J/H=\lambda+v/\lambda>13.0546$ and $(J+U)/H<14.1567$.

At cyclic distance $r\le5$ the probability of both groups being active is $(3-r)_+/11$. For the same group subtract the prime and composite diagonals $t$ and $1.89t$ from their respective second moments. Divide the expected products by $t^2(1-1/N)$ at zero and $t^2$ elsewhere. Uniform permutation gives the ordered distinct-label values in units of $d^2$ with $d=t/N$. [The checker](tests/model.py) verifies all rows of the table in shift section 3, both additional contrast inequalities there, the signed prime bounds and the displayed projected inequalities using exact rational arithmetic.

[The resulting law](tests/model.txt) has no separated pair. Its active triple has total composite score $3.306$, well below the target in (1). It has $R_0>1.26216$, $R_0-.84\bar R>.50923$ and $R_0-\bar R>.36581$. Thus the specified inequalities alone cannot give separation. The law has no prescribed divisor marks, arithmetic progression, actual polynomial rows or factorization profiles. It does not test the separate signed score on products with four or more factors. In particular it neither disproves the sought arithmetic inequalities nor establishes a case against the original Erdős conjecture.
