# A uniform factorization estimate with a prescribed divisor

**Paper argument on the actual G41 progression.** This extends the one-label estimates of [Removal](../alternate/reserve/Removal.md), [OneLargeCount](../alternate/correlation/OneLargeCount.md) and [Score](../credit/Score.md). It uses the same exceptional-prime reservation, the ordinary character large sieve and the effective prime estimates there. The estimates below require review and formalization. They concern one label at a time. They give no law for two simultaneous factorizations or for occupancy.

## 1. Claim and normalization

Take \(\eta=10^{-8},\ \beta=.4875,\ Y=X^\eta,\ A=(15/42,41/84]\). Let \(x_p=\log_X p\), let \(E(t)\) mean squarefree with every prime factor above \(Y\), and put
\[
 N_A(t)=\sum_{p\mid t,\ p\ {\rm prime}}1_{x_p\in A},\qquad
 \lambda_A(t)=(-1)^{\Omega(t)+1}(1-N_A(t)).
\]
Here \(\Omega\) counts prime factors with multiplicity. On the sample at most two prime factors, even counted with multiplicity, have sizes in \(A\). For each label \(i\) write
\[
 S_i=\sum_n P(n)^2 1_{T_i(n)\ {\rm prime}},\qquad
 W_i[f]=\frac{\sum_n P(n)^2 1_{E(T_i(n))}f(T_i(n))}{S_i}.
\]
The denominator is positive, as shown below. This measure has prime mass 1.

Uniformly in \(i\) and in **each fixed** \(q\le X^\beta\) satisfying \(E(q)\), including \(q=1\),
\[
 \begin{split}
 |W_i[1_{q\mid t}\lambda_A(t)]|&<10^{-45}/q,\\
 W_i[1_{t=qp,\ p\ {\rm prime}}]&>.99/q,\\
 |W_i[1]-B(1)|&<10^{-8}.
 \end{split}                                                        \tag{1}
\]
The second event includes primality for \(q=1\). The third estimate uses the positive density \(B\) defined next. No averaging over \(q\) occurs.

Here is a stronger comparison from which (1) follows. Let \(u=\log_X q,\ \xi(t)=\log_X t\), and \(h_0=100000100\). Partition the log-size range above \(\eta\) into at most 64 fixed intervals, taken open on the left and closed on the right. The intervals can be chosen separately for each fixed \(i,q\). Let \(b_h\), for \(1\le h\le h_0\), be symmetric real functions of the interval assignments of \(h\) slots, of absolute value at most 1. Write \(b(t/q)\) for this rule on the prime factors of the residual integer, which is always bigger than 1 on the event used. Put
\[
 G_b(v)=\sum_{h=1}^{h_0}\frac1{h!}
   \int_{\substack{\sum x_j=v\\x_j>\eta}}
   b_h(x_1,\ldots,x_h)\frac{dx_1\cdots dx_{h-1}}{\prod_{j=1}^h x_j}.
                                                                  \tag{2}
\]
The last variable is eliminated by the sum, with no surface measure factor. For \(h=1\) the term is \(b_1(v)/v\) when \(v>\eta\), and zero otherwise. Let \(B(v)=G_1(v)\) for all weights one. Let the overbar denote the ordinary length average in the whole interval \(J_i\) of the form value \(t\), before restricting to its residue class. Then
\[
 \left|q W_i[1_{q\mid t}b(t/q)]-
         \frac{\overline{G_b(\xi(t)-u)}}{\overline{1/\xi(t)}}\right|
       <10^{-100}.                                                   \tag{3}
\]
Indicator weights in this formula only need to be evaluated when \(q\mid t\). The same principle applies to very short bins. There is no minimum bin width because the error here is absolute.

## 2. Scales, moduli and exceptions

Use the parameters of [G41](../Theorem.md) and Removal §§1–2. To distinguish the height scale from \(B(v)\), write \(B_0=\log M,\ H=\exp(B_0^{.4}),\ V=\log X,\ a=V^{.1}\). Also write \(D\) for the slope denominator, \(F_i=(D/c_i)W\), \(\rho=\varphi(W)/W\), and \(N_0=.002X/W\). Then
\[
 |J_i|=N_0 F_i,\quad \varphi(F_i)=\rho F_i,\quad
 1\le \xi(t)\le1+\epsilon_k,\qquad \epsilon_k=.000001/k
 \quad(t\in J_i).
\]
Every prime of \(F_i\) divides \(W\). The possible reserved prime divides neither \(F_i\) nor any moving modulus below.

For fixed \(q\), write \(J'=J_i/q,\ x=\sup J'\). All real endpoints and intermediate points \(y\in J'\) satisfy
\[
 X^{.5125}\le y\le 10DX/q,\qquad B_0/2\le\log y\le2B_0 .
\]
Indeed \(0\le B_0-V=\log(D/S)\le\log D<V^{.005}\), so \(.5125V>B_0/2\). The small exponents in the argument have large margins. We use
\[
 \log V>2\cdot10^7 k^2,\quad \log(10D),\ \log W,\ \log F_i<V^{.005},
 \qquad 10^6(1+k+2^{4k+3})(1+\log V)^2<V^{.005}.
\]
In particular \(10^{12}a<V^{.4}\), \(10^{12}<V^{.001}\) and
\((1+2V)^{2h_0+4k+100}<e^{.001a}\).

Let \(P_i\) be the short polynomial with the divisibility indicators of label \(i\) replaced by zero. It agrees with \(P\) whenever \(T_i\) has all prime factors above \(Y\), including repeated factors. Indeed a single polynomial coordinate tests only primes at most \(X^{10^{-14}}\). In the expansion of \(P_i^2\), each compatible assignment of ordinary roots has moving modulus \(l\le X^{.025}\). By the transformed-root property it puts \(T_i\) in a reduced class modulo \(m=F_i l\le Q=X^{.026}\). All primes of \(m\) are below \(Y\). In particular \((m,q)=1\). The equation \(T_i=qr\) puts \(r\in J'\) in that reduced class multiplied by \(\bar q\bmod m\). Conversely that condition on \(r\) gives one node of the assigned progression. **The divisor \(q\) does not multiply \(m\) in the estimate for \(r\).** It scales the interval and permutes the units. This leaves \(Q/\sqrt{x}\le X^{-.23025}\).

We can dispense with prime repetitions before expanding the signed rows. At any sample node,
\[
 |P(n)|\le (1+V)^k 2^{\sum_j\omega_{>Z}(T_j(n))},\qquad
 |P(n)|^2\le X^{10^{-40}},
\]
where \(Z=2^{k^{3/2}}\) and \(\omega_{>Z}\) counts distinct prime divisors above \(Z\). For the first bound expand \(\prod_{p\mid m_j}(1/p+1_{p\mid T_j})\) in each squarefree coordinate. The selected factors give a divisor of \(T_j\) with primes above \(Z\), and the remaining reciprocal sum is at most \(1+V\). For the second bound use \(\sum_j\omega_{>Z}(T_j)\le2kV/\log Z\). For \(r\le x\) the number divisible by a square of a prime above \(Y\) or by a prime of \(q\) is at most
\[
 x/(Y-1)+x\omega(q)/Y <10^8 x/Y .
\]
Here \(\omega(q)\le\beta/\eta\). The count uses all integers up to \(x\), so it is uniform even for an unusually placed residue class. On the allowed residual factorizations we can now count ordered tuples with weight \(b_h/h!\) and allow repeated primes and primes of \(q\). This is exact on squarefree products prime to \(q\), and its absolute weight per integer is at most one by unique factorization. The discrepancy in the weighted sample is below \(xe^{-a}\) by the preceding pointwise estimate. In particular the error scales with \(x=\sup J_i/q\) even when \(q\) is large.

## 3. A uniform discrepancy bound at the shorter length

Let \(f_b(r)\) be the ordered tuple count just described with every prime above \(Y\). Define
\[
 C_b=\frac1V\int_{J'}G_b(\log_X t')\,dt'.
\]
For this fixed \(q\) let \(E_b(m)\) be the maximum over reduced classes \(c\bmod m\) of
\[
 \left|\sum_{\substack{r\in J'\\ r\equiv c\bmod m}}f_b(r)
                         -C_b/\varphi(m)\right|.
\]
On moduli avoiding the reservation we claim
\[
 \sum_{m\le Q}^{*}\tau(m)^{2k+1} E_b(m)< x e^{-.2a}.                   \tag{4}
\]
The star here means that the reserved prime, if present, does not divide the modulus. This filter is applied before Cauchy.

### One remaining prime

Use [Removal (3)](../alternate/reserve/Removal.md) at all \(y\in J'\). Its hypotheses hold by §2, with \(Q<X^{.027}<y^{.4995}\). On this filtered set of moduli \((\log y)^{.1}\ge(.5125)^{.1}a>.9a\), so the summed absolute error for \(\psi(y)\) is below \(xe^{-.72a}\). The total loss from higher powers is at most \(4Q\sqrt x(1+V)^2\), which is below \(xe^{-a}\). Partial summation against \(1/\log y\) on each of at most 64 intervals and summation of the endpoint and integral errors now give \(xe^{-.65a}\) as an unweighted error bound for this contribution. This estimate compares directly with the one-slot integral in \(C_b\) divided by \(\varphi(m)\). The partial summation uses the summed discrepancy at each endpoint of integration, without moving a supremum over endpoints inside the modulus sum.

### Two or more remaining primes

Here are the uniformity details of [OneLargeCount §2](../alternate/correlation/OneLargeCount.md) at the new length. We keep the same \(a=V^{.1}\) throughout. Put \(R_0=\exp(10^9a)\). For the small primitive conductors through \(R_0\) avoiding the reservation, use the extension of Removal (2) there to \(y\ge Y\). In the reduced-class calculation the moduli \(Wr\), \(r\le R_0\), avoid the exceptional conductor, and are at most \(\exp(2\cdot10^9a)\). The lower bound for the logarithmic saving in the low-zero sum is \(V^{.6}/(4\cdot10^9)\), since \(\log y\ge10^{-8}V\) and \(B_0\le2V\). The comparison with \(H^3\) and the upper-modulus losses thus still gives the same \(H^{-1/5}\) bound in Removal (1), by the scale inequalities in §2. The passage to the character estimate, including the unmodulated case, costs at most the change to \(H^{-1/6}\). No assertion about an unrestricted family of moduli is needed.

For \(2\le h\le h_0\), split each prime range \((Y,x]\) at the interval assignments and also at ratios \(1+\delta\) with \(\delta=e^{-2a}\). These subdivisions can be made by adding the at most 63 interior cuts to a geometric mesh. There are fewer than \((6V/\delta+64)^h<e^{4\cdot10^8a}\) boxes for any \(h\). Keep those meeting the total product interval. The product of upper endpoints is at most \(2x\) since \((1+\delta)^{h_0}<2\). Within a box the coefficient \(b_h/h!\) is constant. First compare full boxes with their average over units modulo \(m\).

Write \(m=rd_0\) for a primitive conductor \(r>1\) and the remaining factor on induction. Mask every slot by coprimality to \(d_0\). The factor \(1/\varphi(m)\) from orthogonality is at most \(1/(\varphi(r)\varphi(d_0))\). For \(r\le R_0\) the first slot with upper endpoint \(A_1\ge Y\) costs at most \(A_1 H^{-1/7}\), by the character estimate, prime-power removal, partial summation and the loss of at most \(2V\) primes dividing \(d_0\). The remaining slots are bounded trivially. Thus the sum over these conductors and \(d_0\) costs at most \(2xR_0(1+2V)^2H^{-1/7}\) per box.

For \(r>R_0\) let \(C\) be the product of upper endpoints of the remaining slots. The convolution of those slots has squared norm at most \(((h-1)!)^2 C\), by unique factorization. With \(d_0\) fixed both coefficient sequences are independent of \(r\), and \((h-1)!\) is absorbed by \(h!\). Cauchy and the [multiplicative large sieve, equation (6.1)](https://arxiv.org/pdf/1309.2730v2#page=16) on \(U<r\le 2U\) give an upper bound
\[
 \frac{\sqrt{A_1 C(A_1+4U^2)(C+4U^2)}}{U\varphi(d_0)}
 \le \frac{100x}{\varphi(d_0)}
       \left(\frac1U+\frac1{\sqrt{A_1}}+\frac1{\sqrt C}
                                     +\frac U{\sqrt x}\right).
\]
Here \(A_1,C\ge Y,\ A_1 C\le2x,\ R_0\le U\le Q\). The first saving is at least \(e^{10^9a}\) in the denominator, the others at least \(X^{\eta/2}\), using \(U/\sqrt{x}\le X^{-.23025}\). Summing \(d_0\) and the at most \(2V\) blocks, including the preceding small conductors, costs less than \(xe^{-9\cdot10^8 a}\) per box. This pays for all boxes and lengths.

For boxes straddling the two endpoints of the total product, all their tuples lie within a factor \(1+2h\delta\) of one endpoint. At a fixed \(h\), even with unit box weights before factorial division, this costs at most \(100h\delta x\) unrestricted mass. This follows by counting integers and using the bound \(h!\) on the number of orders. For the restricted part of each such box use the discrepancy of the full box with unit weight before factorial division, plus twice the unrestricted mass divided by \(\varphi(m)\). This works for either sign of \(b_h\). Removing coprimality to \(m\) in the main count costs at most \(2Vx/(Y\varphi(m))\) per modulus by counting multiples. With \(\sum_{m\le Q}1/\varphi(m)\le(1+2V)^2\), the error after summing \(h,m\) is below \(xe^{-1.5a}\).

### Continuous main term and the divisor weight

In the unrestricted count replace primes by \(dt'/\log t'\) successively in the \(h\) variables. For fixed remaining product \(c\), each replacement has at most 64 intervals with constant weights. The total error for that variable is bounded by \(6400(x/c)H^{-1/7}\) using the unmodulated estimate above. The remaining reciprocal sums or integrals cost at most \((1+2V)^{h-1}\). Even after summing over lengths and slots the replacement cost is below \(xe^{-10a}\), since \(6400h_0^2(1+2V)^{h_0}H^{-1/7}<e^{-10a}\). Changing prime coordinates to log sizes gives the factor \(\prod e^{Vx_j}=\exp(V\sum x_j)\). Passing from the last log size to the whole product \(t'\) supplies \(dt'/(Vt')\), giving precisely (2) and \(C_b\). The error remains below \(xe^{-9a}\) after summing \(1/\varphi(m)\).

Thus including the one-slot contribution gives \(\sum_{m\le Q}^* E_b(m)<xe^{-.6a}\). Also \(E_b(m)\le 10x/\varphi(m)\) from \(|f_b|\le1\), counting integers and the unrestricted integral replacement above. Cauchy and Removal (4) at exponent \(4k+2\) give
\[
 \left(\sum_{m\le Q}^*\tau(m)^{2k+1} E_b(m)\right)^2
 \le 10x^2 e^{-.6 a}(1+2V)^{2^{4k+3}} < x^2 e^{-.4a},
\]
proving (4).

## 4. Cancelling the identical row factor

Let \(A_i\) denote the expectation of \(P_i^2\) under independent complete residues avoiding root \(i\) at each polynomial prime. The one-blank-row comparison in [G39 Price (15)](../../g39/Price.md), with the updated row lengths in [G41](../Theorem.md), gives \(A_i\ge (1-10^{-8})I^{k-1}J_1^2>1/2\). Only this lower bound is used. In particular the signed comparison cancels the exact common factor before using any relative approximation.

For each \(l\) in §2 the total absolute coefficient of all its assignments is at most \(100(1+V)^{2k}\tau(F_i l)^{2k+1}\) by the short-row expansion of Removal §4. Each assigned prime has at most \(k\) owners and three nonempty choices of row membership. Stripping those primes leaves harmonic sums bounded by \((1+V)^{2k}\). Apply (4) to the assigned class of the residual integer. On recombining the main terms the factors \(1/\varphi(l)\) are exactly the conditional probabilities of the tested roots, since each allowed owner has probability \(1/(p-1)\) at a tested prime \(p\). The permutation by \(q^{-1}\) has no effect on these factors. This gives
\[
 \sum_n P(n)^2 1_{E(T_i(n))}1_{q\mid T_i(n)} b(T_i(n)/q)
             =\frac{A_i C_b}{\varphi(F_i)}+\mathcal E,
 \qquad |\mathcal E|<x e^{-.15a}
\]
including the earlier repetition error. This transfer uses the complete residue law only after estimating the actual counts.

Set \(K_i=N_0 A_i/(\rho V)>0\). Changing variables \(t=qt'\) in \(C_b\) gives
\[
 \frac{A_i C_b}{\varphi(F_i)}
       =\frac{K_i}{q}\,\overline{G_b(\xi(t)-u)} .
\]
By \(qx\le10DX,\ N_0=.002X/W,\ A_i>1/2\), we have \(qx/K_i\le 10^4 DWV<e^{.01a}\). Therefore the error in units of \(K_i/q\) is below \(e^{-.1a}\), uniformly in \(q\). Take \(q=1\) and retain only \(h=1\) to get
\[
 S_i/K_i=\overline{1/\xi(t)}+e_i,\qquad |e_i|<e^{-.1a}.
\]
The average on the right belongs to \([1/(1+\epsilon_k),1]\), so \(S_i>0\).

For the uniform bound on the numerator, note that \(|G_b(v)|\le B(v)\). In the whole range \(\eta<v\le1+\epsilon_k\) all nonempty simplex terms have \(h\le h_0\). Multiplying the integrand by \(\sum_j x_j=v\) and cancelling one reciprocal at a time gives
\[
 v B(v)=1+\int_\eta^{v-\eta} B(y)\,dy,                              \tag{5}
\]
where the integral means zero for \(v\le2\eta\). Indeed eliminating the variable whose reciprocal was cancelled leaves the remaining sum below \(v-\eta\). The \(h\) identical contributions change \(1/h!\) to \(1/(h-1)!\). Induction in intervals of length \(\eta\) gives \(B(v)\le1/\eta\), starting with \(B(v)=1/v\) up to \(2\eta\). For \(v>2\eta\) the inductive upper bound for the right side is \(1+(v-2\eta)/\eta\le v/\eta\). Thus division by the actual prime denominator costs less than \(10^9 e^{-.1a}<10^{-100}\) in the ratio formula. This proves (3).

## 5. Signed and positive densities at the actual endpoints

For \(b_h=(-1)^{h+1}\) write \(L(v)=G_b(v)\). The same cancellation leading to (5) gives \(vL(v)=1-\int_\eta^{v-\eta}L(y)\,dy\). Consequently \(vL(v)=D_*(v/\eta-1)\), where \(D_*=1\) on \([0,1]\) and \(zD_*'(z)=-D_*(z-1)\) above 1. This is the Dickman delay equation. For completeness \(zD_*(z)=\int_{z-1}^zD_*(t)\,dt\) for \(z\ge1\), by differentiating and checking at 1. The identity excludes a first zero and the differential equation then shows monotonicity. It follows that \(D_*(z)\le D_*(z-1)/z\le1/\lfloor z\rfloor!\) for \(z\ge1\), by induction.

For each actual total \(\xi=\xi(t)\), put \(v=\xi-u\). Then \(v\ge 41/80>41/84\), and
\[
                   v-x\ge41/80-41/84=41/1680>.024
                          \qquad(x\in A).
\]
Thus both \(L(v)\) and every \(L(v-x)\) here are at most \(42/1001!<10^{-297}\), since \(1001!\ge2^{1000}>10^{300}\). Mark one residual prime of size in \(A\). The one-slot mark vanishes because \(v\notin A\). For higher terms choosing the marked coordinate changes \(1/h!\) to \(1/(h-1)!\) and reverses the alternating sign. Hence the density for \(\lambda_A(qr)\) is
\[
 (-1)^{\Omega(q)}
  \left((1-N_A(q))L(v)+\int_A L(v-x)\,\frac{dx}{x}\right).              \tag{6}
\]
There is at most one marked factor of \(q\), and \(\int_A dx/x=\log(41/30)<1\). To apply (3), split the residual prime range at the two endpoints of \(A\). For interval assignments with more than two marked factors including those of \(q\), set the weight to zero. Such assignments cannot occur at total size \(\xi\le1+\epsilon_k\), since \(3(15/42)>1+\epsilon_k\). The resulting bounded weights are exact in (6) and on the sample. The bound for (6) is uniform in \(\xi\), hence also holds for its mean. This and (3) give the first inequality of (1).

Keeping just one residual prime gives density \(1/v\ge 1/(1+\epsilon_k)\), which yields the second inequality of (1). For total mass take \(q=1\) and all weights one. On \([1,1+\epsilon_k]\), (5) gives \(vB'(v)=B(v-\eta)-B(v)\), so \(|B'(v)|\le1/\eta\). In particular
\[
 \left|\frac{\overline{B(\xi(t))}}{\overline{1/\xi(t)}}-B(1)\right|
   \le 3\epsilon_k/\eta.
\]
Adding \(10^{-100}\) from (3) proves the final inequality of (1). These bounds keep the literal interval endpoints and the actual weighted prime mass throughout.

## Scope of the uniformity

The argument estimates a fixed-divisor mass with absolute error proportional to \(1/q\). It permits a separate choice of interval weights for each \(q\). Summing a family of such errors requires accounting for its coefficients and reciprocal divisor mass. It does not authorize conditioning on prime hits on other labels or assuming independence of two labels. [The exact arithmetic check](checks/fixed.py) verifies the endpoint, exponent and normalization comparisons with integers and rational numbers. It does not check the analytic estimates. [The recorded output](checks/fixed.txt) can be reproduced from this directory in the verified offline worker.

    bash ../wide.sh - < checks/fixed.py > checks/fixed.txt
