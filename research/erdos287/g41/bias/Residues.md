# A test of the common argument

**On the original integers a residue check succeeds at every marked prime.** With either law in [Comparison](Comparison.md) the same check, weighted by prime hits, retains less than $10^{-1000}$ of its original expectation. In fact the list of small divisibility observations pins down the common argument outside a set whose contribution to the actual score is below $10^{-500}$. This gives a way to distinguish simultaneous labels from separate replacements. It does not bound the score on the reconstructed arguments.

## A cheap observable

Let $\eta=10^{-8}$ and take the prime band
\[
  {\cal P}=\{p:X^{\eta/2}<p\le X^\eta\},\quad
  S=\sum_{p\in{\cal P}}1/p,\quad
  L(n)=\sum_{p\in{\cal P}}\sum_j1_{p\mid T_j(n)}.
\]
Every mark is on an ineligible label. Thus all the marks and their indices are frozen in the resampling schemes. The reserved prime, wheel primes and polynomial primes lie below this band. In particular every $p$ in it divides at most one label at each actual $n$. The reciprocal estimate in [Removal](../alternate/reserve/Removal.md) gives $.69<S<.70$.

The elementary residue calculation gives
\[
 |\langle 1_{p\mid T_j}\rangle-m/p|<X^{-.9},\qquad
 \langle (L-kS)^2\rangle\le2k.                                  \tag{1}
\]
In detail, the same first estimate holds for two specified marks at different primes, with $m/(p p')$ as main term. Expand $P^2$ and count by the Chinese remainder theorem. No new prime touches any old row. At each compatible assignment the continuous count is divided by the product of the specified primes. Removing the integer rounding in both counts costs at most two per row pair. The total absolute coefficient sum of $P$ is bounded by $X^{.0125+1/(10k)}$. Indeed a product $d\le X^{.0125}$ is squarefree with factors above $Z$, has at most $k^{\omega(d)}$ placements, and the unexpanded local factors give coefficient sum at most $2^{\omega(d)}$. Use $Z\ge k^{902k}$.

After squaring and dividing by $N_0 I^k$, the stated error follows. Thus up to an error below $X^{-.89}$ the second expression in (1) is $m\sum_p(k/p)(1-k/p)$, because the roots at a prime are disjoint. Summing the errors costs at most $10 k^2 X^{2\eta}$ times the individual bound. This argument does not require any two-prime discrepancy estimate.

## Checking the shift

Use the statistic on a vector of integers $(t_i)$
\[
 D(t)=\sum_{i\ne j}\sum_{p\in{\cal P}}
   1_{t_i\ {\rm prime}}\,
   1_{p\mid t_j}\,1_{p\mid c_i t_i+h_j-h_i}.
\]
It uses an arbitrary single-label observation times one short mark. On simultaneous values
$c_iT_i+h_j-h_i=c_j T_j$, so $D=C_{\rm all} L$ exactly, with $C_{\rm all}$ the total prime count. A prime hit at $i$ never carries a band mark. By [the mask bound](Mask.md), $p_i\ge1/(10^8+1)$ since $W_i(1)\le1/\eta+10^{-8}$. Hence
\[
 \langle C_{\rm all}^2\rangle
 \le\left\langle\left(\sum_i B_i\right)^2\right\rangle
 \le 121(10^8+1)^2 \mathcal E\lambda^2 <10^{20}.
\]
Here $B_i$ denotes eligibility. Cauchy with (1) gives
\[
 \left|\frac{\langle D\rangle}{H kS}-1\right|
 \le\frac{10^{10}\sqrt{2k}}{H k S}<10^{-500}.
\]
No individual prime-pair law appears in this comparison.

For a resampled vector, each term of the expected weighted sum is instead exactly
\[
 \frac{\langle B_i\,1_{p\mid T_j}\rangle}{\langle B_i\rangle}
          \langle 1_{T_i\ {\rm prime}}\,1_{p\mid T_j}\rangle.
\]
Indeed the first mark at $j$ is frozen. The new label $i$ can hit only when originally eligible and then has its original conditional law. Under that single-label law the last divisibility is evaluated at the original argument for the drawn value. Thus the formula uses that label's true marginal. By (1) the numerator of the ratio is at most $2/p$, and $\langle B_i\rangle\ge\langle I_i\rangle>1/k$ by [Mask §4](Mask.md). The ratio is at most $2k X^{-\eta/2}<10^{-1000}$. Sum the nonnegative terms.

This calculation matters for interpreting the negative examples. Agreement between artificial laws on short observations does **not** imply agreement with all their values on the actual sample. In particular a function of one label that explicitly tests the residue forced by another can distinguish the laws decisively. The equality $D=C_{\rm all}L$ also shows the limit of this specific test. On the actual values it simply reweights the first prime moment by a sharply concentrated count.

## Recovering the argument

If $L\ge 2\cdot10^8$, multiply any $2\cdot10^8$ different marked primes. The product exceeds $X$. For each mark $(p,j)$ the required residue is
\[
             n\equiv -(u+h_j)D_{\rm slope}^{-1}\pmod p,
\]
where $D_{\rm slope}$ is $D$ of [the setup](../Theorem.md). Thus the marks select at most one integer in the original interval of length $.002X$. This statement uses the full set of answers in a nonlinear way. Their product is well outside the short modulus budget.

By (1) the mass of smaller $L$ is at most $2k/(kS-2\cdot10^8)^2<5/k$. The absolute integrand of the excess after summing over groups and dividing by $H$ is at most $1+10^{12}(\sum_i B_i)/H$, with squared norm below $10^{45}$. Cauchy makes the contribution of this exceptional set less than $10^{-500}$. No independence assumption enters this reconstruction.

One can also reconstruct from **three** marks if allowed to use primes above the mask threshold. Apply (1) with the band $(X^{.334},X^{.335}]$, replacing $.69<S<.70$ by $.002<S<.004$. The sum of rounding errors is now below $X^{-.22}$ since $2(.335)=.67$. Each prime still gives at most one mark and each label has at most two marks since $3(.334)>1+.000001/k$. Discarding the eligible labels removes at most $2\sum B_i$ marks. Except when the new $L$ is below $.001k$ or $\sum B_i>.0004 k$, at least $.0002 k$ marks remain on frozen labels. These exceptions have total mass at most $2\cdot10^6/k+10^{20}/(.0004k)^2$. The same Cauchy calculation gives a score cost below $10^{-500}$. Any three surviving marked primes have product above $X^{1.002}$, so they again recover the unique argument.

Both reconstructions are information statements. Computing the score at every recovered argument would still require controlling simultaneous primality and factor sizes. These estimates alone do not imply the desired bound.
