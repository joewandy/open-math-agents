# Removing a prime hit and comparing the other labels

**A single test on the actual progression.** Select one prime hit with probability proportional to its point weight. Delete it and look at the other labels in its group. Compare with choosing a point by weight, a group uniformly and a label uniformly, then deleting that label. The remaining integers always stay at the same argument. An upper bound of **.00857** for the first mean minus the second in (1) below would give the target. A difference above **.00983** would refute it. Neither threshold is an observation.

## What to average

With $Y,C,t,\mu,m,\mathcal E$ as in [Comparison](Comparison.md), write $Z$ for the sum of **composite** scores divided by $t$. Thus $Y/t=C/(3t)+Z$. Let $z_i$ be label $i$'s contribution to $Z$, with $z_i=0$ on a hit, and $I_i$ its prime indicator. Let $K=2^{4079}$ be the number of labels in each group. Use
\[
 h(c)=\frac{.0394}{c+1.4}+\frac{.1495}{(c+1.4)^2}
             +\frac{.5387}{(c+1.4)^3},\qquad F_i=h(C-I_i)(Z-z_i-1).
\]
The joint estimate sought here concerns
\[
 \boxed{\displaystyle
 \delta=\mathbf E_P F_i-\mathbf E_R F_i,\qquad
 \mathbf E_P G_i=\frac1t\mathcal E\sum_i I_i G_i,\qquad
 \mathbf E_R G_i=\frac1{m K}\mathcal E\sum_i G_i .}                    \tag{1}
\]
Sums inside $\mathcal E$ run over the current group. Both measures have mass one. The first choice gives groups with several hits more weight. A prime never contributes to its own test. The function $h$ decreases, with $0<h(c)\le h(0)<.301$ and $c h(c-1)\le.5$ for $c\ge1$. This controls large counts without estimating fourth moments. The score factor itself may be large.

## Why the test works

Put $U=1_{C>0}$ and $k(c)=c h(c-1)-t h(c)$, taking the first term to be zero at count zero. The choice of $h$ makes
\[
     .9584\le r(c):=1_{c>0}-k(c)\le.9606
                  \qquad(c\ge0,\quad 3.187\le t\le3.194).             \tag{2}
\]
These are uniform inequalities for integers. Use the lower endpoint of $t$ for the lower bound and the upper endpoint for the upper bound. Check zero and one directly. For $c\ge2$ multiply each difference by $(c+.4)^3(c+1.4)^3$. Each result is a polynomial of degree at most six with nonnegative coefficients in the basis $\binom{c-2}{j}$. [The coefficients](checks/deletion.txt) are the consecutive forward differences at two. [The calculation](checks/deletion.py) checks the signs with rational arithmetic. A search for a weighted difference of counts suggested this form. Its verification does not posit a law for those counts.

Now let $D=\mathcal E[k(C)(Z-1)]$. The [original excess](../credit/Score.md) satisfies
\[
 \Theta-D=\frac13+\mathcal E[r(C)(Z-1)] .
\]
This uses $\mathcal E C=t$ and $UC=C$. Uniformly,
\[
  \mathcal E Z=\mu-1/3,\qquad \mathcal E(-Z)_+\le N/H,\qquad
  \mathcal E|Z|<.699 .
\]
Use [the one-label estimates](Marginal.md) $.999131\le\mu\le.999132$ and $N/H\le.016108$, and [the mass bounds](Mask.md) $.99999\le m\le1.00001$. From (2) an upper bound for $\Theta-D$ is
\[
 \tfrac13+.9606(.999132-\tfrac13)+(.9606-.9584).016108-.9584(.99999)
 < .01455.
\]
Interchange the coefficients on the two signs and take the opposite endpoints to get $\Theta-D>.01078$. In particular **$D\le.02745$ suffices**. The arithmetic in these bounds is conditional on the indicated paper inputs.

## Exact normalization after deletion

For a hit the deleted label has $z_i=0$, so its contribution to $t\mathbf E_P F_i$ is already the first term in $D$. For the ordinary deletion,
\[
 \left|\sum_i F_i-K h(C)(Z-1)\right|
 \le C|h(C-1)-h(C)|(|Z|+1)+h(C)\sum_i|z_i|.
\]
The first count factor is at most $.5$. Also $\mathcal E\sum_i|z_i|<.699$. Thus replacing $t\mathbf E_R F_i$ by $(t/m)\mathcal E h(C)(Z-1)$ costs less than $10^{-1200}$ using the actual $K$. Removing the $1/m$ costs at most $3.194(.99999^{-1}-1).301(1.00001+.699)$. The combined loss is below $.000017$. It follows that
\[
                 .0107 < \Theta-t\delta < .0146.                    \tag{3}
\]
[Research Workspace](rw/deletion.rw) checked [the conditional implications](rw/deletion.json) for the two thresholds in (1) and for $D$. The signs matter. A large negative difference helps the target.

This criterion avoids the fourth-degree growth of [the other test](Quartic.md). It still uses the full count among the remaining labels. The comparison in (1) is sensitive to their joint arithmetic and does not follow from a theorem for one fixed pair. At a prime hit the other values are $(c_i T_i+h_j-h_i)/c_j$. The task is to control their average test value on that slice of the original sample.

[The Lean proof](formal/DELETION.md) checks (2) independently in an ordinary polynomial basis and verifies the bounds on the weighted excess in terms of D. The probability conversion and the arithmetic comparisons are separate paper calculations.
