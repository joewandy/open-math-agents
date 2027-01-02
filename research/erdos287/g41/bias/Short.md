# Short divisor tests on all the other labels

**Cancellation on the actual progression.** The centered prime test in [Partners](Partners.md) has negligible correlation with the entire part of the deletion test supported on products of divisors through $X^{.474}$. The number of other labels in a product need not be bounded separately. This estimate applies to fixed coefficients. The coefficients of the stopped remainder in [Crossing](Crossing.md) still depend on other divisibility observations, so they are outside the estimate.

Use $V=\log X$, $a=V^{.1}$, $Y=X^{10^{-8}}$, the original short weight, wheel and reservation. Fix the label $i$ under test. A mark $(j,p)$ denotes $p\mid T_j$ with $j\ne i$ and $p\nmid W'$. For a finite set $D$ of marks with distinct primes write $d(D)=\prod_{(j,p)\in D}p$ and $M_D$ for the product of its indicators. Incompatible owners at the same prime contribute zero. For a polynomial
\[
 A=\sum_{d(D)\le X^{.474}} b_D M_D,\qquad |b_D|\le k^3 2^{\#D},
\]
we have, subject to the paper estimates below,
\[
       |\langle(I_i-p_iB_i) A\rangle| < e^{-.05a}.                     \tag{1}
\]
Here $p_i=\langle I_i\rangle/\langle B_i\rangle$ is exact. The bound is uniform over coefficient choices fixed before evaluating the marks. This restriction is necessary.

## The two measures have the same residue factor

For $S$ equal to either the prime indicator or the squarefree $Y$-rough indicator on label $i$, let $C_S$ be the number of integers satisfying it on the full image interval $J_i$ without any congruence restriction. Set $x=\sup J_i$. For moduli through $Q=X^{.4993}$ avoiding the reservation, use
\[
 \sum_{m\le Q}^{*}\tau(m)^{16k}\max_{e\in(\mathbb Z/m\mathbb Z)^*}
 \left|\sum_{u\in J_i,\ u\equiv e\bmod m} S(u)-\frac{C_S}{\varphi(m)}\right|
              < x e^{-.19a}.                                         \tag{2}
\]
The count $C_S$ is a common scalar over the moduli. The power of the divisor function allows simultaneous summation of all coefficients. The bound follows from [Removal §§2–3](../alternate/reserve/Removal.md), [OneLargeCount §2](../alternate/correlation/OneLargeCount.md) and [Fixed §3](Fixed.md) at full length. These are the same non-spectral paper inputs and require review.

Here are details to prevent a loss from the size of the polynomial. For primes use the estimate for $\psi$ on the filtered moduli, partial summation at both endpoints and then the unmodulated prime estimate. The endpoints lie between $X$ and $10DX$ in the notation of G41. The unweighted higher-power error is at most $4Q\sqrt{x}(1+V)^2$. For the rough indicator use all lengths up to $100000100$ with the single lower cut $Y$. Ordered tuples with the reciprocal factorial weight count the squarefree products once and every other product at most once. At lengths at least two both parts of the split in OneLargeCount exceed $X^{10^{-8}}$ and $Q/\sqrt x\le X^{-.0007}$. Thus the full-length argument there applies. In the proof of (4) of Fixed one may stop at the unrestricted main count, omitting the final integral replacement. Removing the nonunit terms in this main count costs at most $2Vx/(Y\varphi(m))$ per modulus.

For repeats with $p>Y$, a reduced class either excludes that prime or contains at most $x/(mp^2)+1$ multiples of its square. Over moduli and primes the unweighted error is at most $x(1+\log Q)/(Y-1)+Q\sqrt x$ plus the corresponding unrestricted main-term error, bounded by $(x/(Y-1)+\sqrt{x})(1+2V)^2$. These bounds retain the unweighted $xe^{-.6a}$ allowance. Pointwise the absolute discrepancy is at most $10x/\varphi(m)$ by counting integers. Apply Cauchy and Removal (4) at power $32k$. The loss $(1+2V)^{2^{32k+1}}$ in the squared estimate is below $e^{.01a}$ at the G41 scale. This proves (2).

At either kind of anchor the indicators at $i$ vanish in $P$, as all its primes lie below $Y$. Expand the resulting square and $A$. A selected prime is assigned to a subset of the two rows and the marks. It has at most $k$ consistent owners, since two different roots cannot hold. All selected primes exceed the wheel cutoff. The remaining unselected contributions cost at most $J^{2k}\le(1+V)^{2k}$ using the monotone coordinate weights. At a fixed squarefree union modulus $l$ the absolute coefficient sum is therefore bounded by
\[
   k^3(1+V)^{2k}(14k)^{\omega(l)}
   \le k^3(1+V)^{2k}\tau(F_i l)^{16k},\qquad F_i=(D_{\rm slope}/c_i)W.
\]
The factor 14 allows seven nonempty row and mark choices and the factor two from the coefficient. Each compatible assignment fixes a reduced class for $T_i$ modulo $F_i l$ because of the shift identity. Its moving exponent is at most $.025+.474=.499$, and $\log F_i<.00001V$. Apply (2) to obtain
\[
        \langle S(T_i) A\rangle=C_S L_A+O_A,\qquad
        |O_A|\le e^{-.15 a}.                                         \tag{3}
\]
Here $L_A$ sums the signed coefficients divided by $\varphi(F_i l)N_0 I^k$ and is **identical** for the two anchors. The error follows from $x/(N_0 I^k)\le5000D_{\rm slope}W$ and the scale estimates of Mask. Also $x |L_A|\le e^{.02a}$ by summing the same coefficient bound with Removal (4). No useful sign for $L_A$ is required.

## Why the tiny error survives summation

At $A=1$ we have $L_1=A_1/(\varphi(F_i) N_0 I^k)$ with $A_1$ from Mask. The prime estimate $\langle I_i\rangle>1/k$ and (3) imply $x L_1>1/(2k)$ since $C_{\rm prime}\le x$. Hence $|L_A/L_1|\le2k e^{.02a}$. Subtract $p_i$ times (3) for eligibility from (3) for the prime. The same subtraction with $A=1$ gives zero exactly on the left. Therefore
\[
 |\langle(I_i-p_iB_i)A\rangle|\le
 2e^{-.15 a}(1+2k e^{.02a})<e^{-.05a}.
\]
This proves (1). Replacing the exact ratio $p_i$ by a rounded density before cancelling could have multiplied its error by the full absolute coefficient sum. Even summing (1) over all labels and dividing by the original $H$ costs less than $10^{-1000}$.
