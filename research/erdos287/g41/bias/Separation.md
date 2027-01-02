# Does missing .042 prevent prime separation?

**No such implication holds in the comparison laws.** The repaired switched law of [Compatible](Compatible.md) has excess above **.0433** and nevertheless pays **more than .1353** per weighted prime hit. This does not give a lower bound on the true payment. The simultaneous integers have extra restrictions, including their common argument. The calculation helps distinguish a sufficient test for a proof from its goal.

## Normalization and repair

Let $O$ be the weighted number of occupied groups, $H$ the weighted number of all hits and $J_C$ the weighted sum of the squares of the counts within each group, all summed over eleven groups. Then $H=11t$, $O=11\mathcal E1_{C>0}$ and $J_C=11\mathcal E C^2$. Cauchy applied to $C=1_{C>0}C$ gives
\[
       H^2\le O J_C,\qquad \frac OH\ge\frac H{J_C}
                            =\frac{t}{\mathcal E C^2}.
\]
The total mass $m$ need not equal one. All three totals use the same weight.

Before repair, domination of each good pair by twice the product and the exceptional-cell estimate in Compatible §2 give $\mathcal E C^2\le t+2(1.00003)t^2+10^{-10}$. The diagonal is $t$, fixed by the single-label marginals. The repair preserves $t$ exactly. By §4 its change in the second moment is at most $mK^2 X^{-.7\eta}<10^{-100}$, since $0\le C^2\le K^2$ and the change of the joint law is bounded in total variation. Thus $\mathcal E C^2<24$ after repair, giving $O/H>3.187/24>.13279$. Keeping $t$ in the expression before dividing gives more.
\[
 \frac{J_C}{H}\le 1+2(1.00003)t+10^{-9}
                \le 1+2(1.00003)(3.194)+10^{-9}<1/.1353.
\]
[Exact arithmetic](checks/compatible.py) and [the conditional calculation](rw/payment.rw) check these margins. The two internally coupled laws need no further independence assumption for this step.

The example separates the occupancy goal from the stronger score test. In these lists one can force two occupied groups at the required distance by counting. Since their values can come from different arguments, this conclusion does not produce the two adjacent integers in G41.

## Priority for the arithmetic proof

For a future investigation of separation, prioritize [Switch §6](Switch.md) and use the [exact count identity](../credit/formal/Occupancy.lean) as a check on any loss. This recommendation is specific to the goal of separation. It does not assert that (1) of [Pivot](Pivot.md) is false on the progression.

In the notation of Switch, let $B$ denote the part of $\mathcal B$ with 4 through 106 factors, excluding length four with largest log size at least $.462$. The paper estimate is
\[
         J_C/H<8.954+.477+.00041+B.
\]
The proof needs only one prime and a signed function of the actual factorization of one other label at a time. In (1) of Pivot every other label enters the simultaneous smaller-divisor condition. Neither estimate is currently available.

* If the additional projection estimates (14) in G41 are justified on the same reserved progression with the permitted methods, $B\le2.38$ would give $J_C/H<11.82$ and force the desired pair by the projection argument. This route bypasses the fixed payment target.
* For payment the exact correction is $132O=23H-J_C+D_{11}$ with $D_{11}\ge0$. In particular $B-D_{11}/H\le2.21$ suffices for $O/H>.086$ on those paper bounds. The simpler condition $B\le2.21$ discards the correction. An estimate with large unsigned losses should be checked against the corrected criterion before being abandoned.

The residual still requires a genuine signed estimate. The count identity alone supplies no bound for the residual, and the good-pair domination from the comparison laws is unavailable on the actual sample. The analytic inputs, including any extra projection moments, need independent review and formal proofs without spectral theory or the generalized Riemann hypothesis. The original G41 proof and the middle interval are separate.
