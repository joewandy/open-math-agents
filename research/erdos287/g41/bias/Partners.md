# Centering the prime test while keeping every partner intact

**On the actual integers the difference between deleting a weighted eligible label and deleting a uniform label is below .000216 for the test of [Deletion](Deletion.md).** The remaining sufficient estimate is
\[
 \boxed{\displaystyle
 \mathcal R=\frac1t\mathcal E\sum_{i\in g} (I_i-p_i B_i)\,
       h(C-I_i)(Z-z_i-1) \le .00835 .}                              \tag{1}
\]
Here $C$ counts primes, $Z$ sums the original composite scores divided by $t$, and $z_i$ is the contribution of $i$ to $Z$. Each $I_i-p_i B_i$ has exactly zero weighted mean on the progression. $B_i$ is the indicator of a squarefree value with no prime factor through $X^{10^{-8}}$, and $p_i$ is its actual conditional prime probability. The function multiplying that difference uses only the other labels. Every value is evaluated at the original argument, even when a partner is selected for a divisibility test. This is a paper result under the one-label distribution and short-row estimates below. **Equation (1) is open.**

## Second moment of the actual sum of composite scores

Write $f_c$ for the original score with value zero on primes. Let $L_j^*$ indicate that $T_j$ has no prime divisor through $X^{1/21}$. The strict lower cutoff in [the score](../credit/Score.md) implies $f_c(T_j)=L_j^* f_c(T_j)$. By [the single-label calculation](Marginal.md),
\[
 \mathcal E\sum_i f_c(T_i)^2\le .1581t
\]
since the prime term in the second moment is $1/9$. For different labels we claim
\[
                \langle f_c(T_i)^2 L_j^*\rangle\le3.33d^2.           \tag{2}
\]
Use the [short square on the partner](../credit/Square.md) with $R=.0476<1/21$ in place of $.237$. On the indicated support of both factors $P=P_{ij}$ and $Z_j^{\rm sq}=S_{\rm sq}$ in the notation there. The square has value one after dividing by $S_{\rm sq}^2$, and is nonnegative elsewhere.

On label $i$ use the nonnegative ordered count of products with two to twenty prime factors in the original score intervals, weighting each tuple by the squared score divided by the factorial of its length. Allow repetitions. This majorizes $f_c^2$. In units of $|J_i|/V$ its unrestricted integral is below $.1581$ by [Marginal](Marginal.md), including the $10^{-8}$ allowance. For clarity, the normalization by the prime integral there uses the average of $1/\xi$ which is at most one. Adding tuples with repeats costs below $10^{-12}$ in these units by summing $10^{24}(|J_i|/p^2+1)$ over $X^{1/21}<p\le\sqrt{10DX}$. Both allowances fit the gap between $.1581$ and $.269153787102-1/9$.

Each term of $P_{ij}^2(Z_j^{\rm sq})^2/S_{\rm sq}^2$ puts $T_i$ in one reduced class or is incompatible, exactly as in [LargeFour §5](../alternate/correlation/LargeFour.md). In particular $q\mid T_j$ requires $c_iT_i\equiv h_i-h_j\pmod q$. The moving support exponent is at most $.025+2R<.121$. The coefficient bound is $(1+V)^{2k+2}\tau(q)^{2k+8}$ by Square. Apply the product-box discrepancy in [OneLargeCount §2](../alternate/correlation/OneLargeCount.md) and [Fixed §§2–3](Fixed.md) with these slot weights. Both split factors exceed $X^{1/21}$ and the fixed interval assignments cost at most $20\cdot21^{20}\cdot10^{24}$. Raising the divisor power from $2k+1$ to $2k+8$ fits the $16k$ calculation of [Removal §§2–3](../alternate/reserve/Removal.md). As in the score transfer take $e^{-.2V^{.1}}$ for the weighted error factor before normalization. With the fixed modulus and endpoint bounds of Mask this costs less than $10^{-8}d^2$.

Consequently the conditional residue calculation in Square is multiplied by at most $.1581$, since the main term for the unrestricted tuple count divides by the same $\varphi(F_i q)$. The overlap argument is unchanged, with $S_{\rm sq}\ge(1-10^{-8})R\rho V$. The resulting bound is $(1.00001\cdot .1581/R+10^{-8})d^2<3.33d^2$. This proves (2) without an estimate for a pair of unrestricted factorizations.

Apply Cauchy within each group to get
\[
 t^2 Z^2\le\Big(\sum_i f_c(T_i)^2\Big)\Big(\sum_j L_j^*\Big).
\]
By (2), the diagonal estimate, $K=k/11$ and $|t/(Kd)-1|<2\cdot10^{-8}$,
\[
 \mathcal E Z^2 \le .1581/t +3.33(Kd/t)^2 < 3.38,\qquad
 \mathcal E(Z-1)^2<3.05 .                                            \tag{3}
\]
For the second assertion use $\mathcal E Z=\mu-1/3$ and $m\le1.00001$.

## Replacing the selection measure

Define $\mathbf E_B G_i=t^{-1}\mathcal E\sum_i p_i B_i G_i$. By the definition of the $p_i$ this measure has total mass one. Take $\lambda=\sum_i p_i B_i$. From [Mask (2), (4) and (7)](Mask.md), $m\le1+2\cdot10^{-8}$, $|p_i L-1|<10^{-12}$ and $p_i\le p_{\max}=2.1\cdot10^{-8}$. Keeping these constants in the second moment gives
\[
 \mathcal E(\lambda-t/m)^2/t^2\le
 \frac{p_{\max}}{t}+
 \frac{(1+10^{-7})(1+10^{-12})^2}{(1-2\cdot10^{-8})^2}
 -\frac1m <1.67\cdot10^{-7}.
\]
Here $\mathcal E\lambda=t$ is exact.

Let $F=h(C)(Z-1)$ with no label removed. Using (3),
\[
 |\mathbf E_B F-\mathbf E_R F|
 \le .301\sqrt{3.05\cdot1.67\cdot10^{-7}}<.000215.
\]
The deletion correction from $F$ to $F_i$ costs less than $10^{-8}$ for the two laws combined. Indeed, the sum of absolute differences over all labels is at most $.5(|Z|+1)+.301\sum_i |z_i|$ by the calculation in Deletion. Multiply its group mean by $p_{\max}/t+1/(mK)$. We obtain
\[
                   |\mathbf E_B F_i-\mathbf E_R F_i|<.000216.
\]
Together with (1) this gives $\mathbf E_P F_i-\mathbf E_R F_i<.008566$, within the sufficient range. [The rational check](checks/partners.py) and [its output](checks/partners.txt) verify the numerical comparisons. In contrast to the conditional expectation calculation in [Baseline](Baseline.md), the partner values here have never been replaced.

The remaining distinction is between two ways of selecting a label among the actual eligible ones. The elementary orthogonality $\langle I_i-p_i B_i\rangle=0$ does not apply after conditioning on the rest of its group. In particular multiplying this identity by a test depending on the other labels would assume the cancellation needed in (1).

[Research Workspace](rw/partners.rw) checks the implication to the original target with [the comparison left as a hypothesis](rw/partners.json).
