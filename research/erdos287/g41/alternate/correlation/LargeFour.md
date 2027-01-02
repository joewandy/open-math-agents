# A signed bound for the large-prime part of the four-factor remainder

**Updated estimate, 1 January 2027.** [Pairing the two least primes](Paired.md) improves the bound below to **.354T** on the very same part of the sum. The proof uses §§1, 3–6 here, including the four-prime distribution argument. See [the separate large-count estimate](../method/Many.md) for a disjoint part.

**First paper estimate.** Use the actual G41 sample and one reservation from [Removal](../reserve/Removal.md), including the possible exceptional prime. For each label let \(B_i\) be \(R_i\) restricted to exactly four factors with largest prime at least \(X^{.462}\). Write \(B_i=B_i^+-B_i^-\) for the positive and negative parts. I obtain
\[
                  \operatorname{Off}(B)<.614T.                     \tag{1}
\]
This includes distinct labels within a group. In particular this part of the two-largest-prime calculation from [Factors](../score/Factors.md) fits the entire allowance by itself. The mixed terms with \(R-B\) and the square of \(R-B\) remain open. No unconditional result in Lean or claim about the full signed inequality follows here.

The proof uses the actual shift to put an ordered four-prime product in a reduced residue class. One side is summed over prime products by the ordinary character large sieve. On the other side a short upper sieve prices the necessary roughness, with one explicitly selected smaller factor when needed. The same side need not be used for the upper sieve in each sign case. No spectral or GRH hypothesis occurs. The analytic estimates below are intended for review alongside Removal, [G39 Price](../../../g39/Price.md) and [G39 Sieve](../../../g39/Sieve.md).

## 1. Four prime slots and two signs

Keep \(\eta=10^{-8}\), \(s=.012,\ L=.474,\ w=.450\). In this note \(w\) is the score width, \(\rho=\varphi(W)/W\) is the wheel density and \(x_p=\log_X p\). Set \(h=.052001\). Write the four prime log sizes in increasing order as \(a,b,c,z\), with \(z\ge .462\), and \(\sigma=a+b+c,\ \delta=\sigma-L\). The total \(\xi=\sigma+z\) is in \([1,1.000001]\). Thus \(\delta\le s+h\).

The following bounds also follow directly by splitting the short Möbius sum on its largest prime as in Factors. The terms including the largest prime vanish since its score is 1 and every further selected factor has score zero. If \(\delta\le0\) the other terms cancel. Otherwise the remaining value is
\[
 B_i=-\sum_{d\mid q_1q_2q_3,\ x_d<\delta}\mu(d)
      \left(1-\sum_{q\mid q_1q_2q_3/d,\ q\ {\rm prime}}g(x_q)\right),
\]
where \(q_1,q_2,q_3\) are the three smaller primes and \(g(x)=\min(1,(x-s)_+/w)\). Here \(x_d=\log_X d\). At most two singletons have size strictly below \(\delta\). If exactly one does, the value is \(g(a)\). If two do, it is zero when \(a+b<\delta\) and \(1-g(c)\) otherwise. With none it is \(g(a)+g(b)+g(c)-1\).

* For \(\delta\ge s\), \(0\le wB_i\le \min(\delta-s,(a-s)_+)\). In the last case \(a\ge\delta\), \(c\le L-\delta\), and all three scores are linear. In the two-singleton case with \(a+b\ge\delta\), use \(c>L-a\).
* For \(0<\delta<s\), only the no-singleton case can contribute. There \(B_i\le0\). Indeed \(a,b\ge\delta\), so if \(c\ge L-s\) both \(a,b\le s\) and the value is zero. For \(c<L-s\), if \(b\le s\) the sum of scores is at most one, and if \(b>s\) the total subtraction in passing from \(\sigma\) to \(w\sum g\) is at least \(2s+\delta\). Moreover
\[
              wB_i^-\le \min(a,s)-\delta .
\]
This follows by bounding the sum of positive parts below by \(b+c-2s\) and by \(\sigma-3s\). A negative value requires \(c<L-s\), hence \(a+b>s+\delta\).

Define two nonnegative counts \(V_\pm(t)\). Sum over ordered prime factorizations \(q_1q_2q_3p=t\), allowing repeated factors, with \(\min x_{q_j}>\eta,\ x_p\ge .462\). Write \(\sigma=\log_X(q_1q_2q_3)\). Assign each tuple the corresponding weight
\[
 \begin{aligned}
 +:\quad &(6w)^{-1}\int_0^h
     1_{\min x_{q_j}\ge s+y}\,1_{\sigma\ge L+s+y}\,dy,\\
 -:\quad &(6w)^{-1}\int_0^s
     1_{\min x_{q_j}\ge y}\,1_{L<\sigma\le L+y}\,dy .
 \end{aligned}                                                       \tag{2}
\]
For the actual four distinct primes the six orders of the smaller factors show \(B_i^\pm\le V_\pm(T_i)\). The new counts permit \(p\) to be any prime in the indicated range.

## 2. A second majorant for each sign

Write \(U_r(t)\) for the odd-index cubic upper prefix sieve of [G39 Sieve](../../../g39/Sieve.md), at level \(X^{.465}\) over primes below \(X^r\) coprime to \(W'\). Write \(U_r^{(p)}\) when the prime \(p\) is also omitted. These sums are nonnegative and majorize absence of all the tested divisors. Define
\[
 \begin{aligned}
 w Z_+(t)&=\int_s^{s+h} U_r(t)\,dr,\\
 w Z_-(t)&=\tfrac{s}{2}U_{s/2}(t)+\int_{s/2}^{s} U_r(t)\,dr
   +\sum_{\eta<x_p<s/2} x_p\,1_{p\mid t}\,U_{s-x_p}^{(p)}(t).
 \end{aligned}                                                       \tag{3}
\]
Then \(B_i^\pm\le Z_\pm(T_i)\). For the first sign integrate up to the least log size. For the second sign the first two terms cover \(a\ge s/2\), since they give at least \(\min(a,s)\) there. For \(a<s/2\) and a negative value the next size satisfies \(b>s-a\). Select the smallest prime itself in the last sum. This extra exclusion is important for avoiding a loss proportional to \(\log(1/\eta)\).

## 3. Four-prime distribution at the required moduli

Write \(J_i\) for the interval of \(T_i\), \(x=\sup J_i,\ A_0=V^{.1}\) for \(V=\log X\). Use \(H=\exp((\log M)^{.4})\), \(Q=X^{.4993}\), the omitted-prime convention and (1)–(4) in [Removal](../reserve/Removal.md). For either sign let \(C_\pm=\sum_{t\in J_i} V_\pm(t)\). Then
\[
 \sum_{\substack{m\le Q\\ m\ {\rm avoids\ the\ reservation}}}
 \tau(m)^{2k+1}\max_{e\in(\mathbb Z/m\mathbb Z)^*}
 \left|\sum_{t\in J_i,\ t\equiv e\bmod m} V_\pm(t)
                   -\frac{C_\pm}{\varphi(m)}\right|
                     < x e^{-.3 A_0}.                                  \tag{4}
\]

Here are the changes to the box argument of Removal §3. Freeze the integration variable \(y\) in (2). Split each of the four prime intervals, with its own individual endpoints imposed, at ratio \(1+\epsilon\), \(\epsilon=e^{-2A_0}\). There are at most \((6V/\epsilon)^4<e^{9A_0}\) boxes. For a box meeting the product region the product of upper endpoints is at most \(2x\). Induce nonprincipal characters modulo \(m=rd\) from conductor \(r>1\), imposing coprimality to \(d\) in each variable. For \(r\le e^{15A_0}\) use Removal (2) on the \(p\) slot, whose lower endpoint is at least \(X^{.462}\). Removing higher powers, applying partial summation and losing at most \(2V\) primes dividing \(d\) gives the bound \(A H^{-1/7}\) for that slot of upper endpoint \(A\). The other slots are counted trivially. Summed with the \(1/\varphi(m)\) factor, this costs at most \(2xe^{15A_0}(1+2V)^2H^{-1/7}\).

For larger \(r\), put \(C\) equal to the product of upper endpoints of the other slots. Their convolution has squared norm at most \(36C\) since each product has at most six ordered representations. With \(d\) fixed the weights are independent of \(r\). Cauchy and the [multiplicative large sieve, equation (6.1)](https://arxiv.org/pdf/1309.2730v2#page=16), over \(U<r\le2U\), give
\[
 \frac{6\sqrt{AC(A+4U^2)(C+4U^2)}}{U\varphi(d)}
 \le \frac{100x}{\varphi(d)}
  \left(\frac1U+\frac1{\sqrt A}+\frac1{\sqrt C}+\frac U{\sqrt x}\right).
\]
Both \(A,C\ge X^\eta\), \(e^{15A_0}\le U\le Q\). Summing the blocks and \(d\), including the preceding small conductors, costs less than \(xe^{-14A_0}\) per box in discrepancy from the average over units.

For boxes crossing an endpoint of the total product, all their tuples have total product within a multiplicative factor \((1+\epsilon)^4\) of that endpoint, and each integer admits at most 24 ordered tuples. For boxes crossing a three-slot threshold \(Z_1\) use the factor \((1+\epsilon)^3\) there. At most \(20\epsilon Z_1\) integers occur, with at most six orders and at most \(4x/Z_1\) choices for the last slot. Here \(\epsilon Z_1>1\). Thus the boundary boxes together have at most \(10^5\epsilon x\) tuples. For any restricted nonnegative subcount in them pay the full-box discrepancy plus twice this unrestricted count divided by \(\varphi(m)\). Summing gives unweighted error below \(xe^{-1.5 A_0}\) after integration in (2). Replacing the unit count by the unrestricted count costs at most \(48Vx/(X^\eta \varphi(m))\) per modulus by counting multiples of prime divisors of \(m\). Each error is also bounded by \(100x/\varphi(m)\). Cauchy with Removal (4), at exponent \(4k+2\), now proves (4). Only moduli avoiding the possible reserved prime enter this Cauchy step.

## 4. The one-site constants

Replace the primes of (2) by \(du/\log u\) successively on \(J_i\), keeping the other variables fixed. One can extend the unmodulated estimate in Removal (2) to all endpoints \(u\ge X^\eta\) used here. In the zero calculation of Removal §2 replace the lower bound \(V^{.6}/30000\) for \((\log u)/(20\log H)\) by \(V^{.6}/(4\cdot10^9)\). Its comparison with \(H^3\) still leaves the stated error, since \(10^{12}<V^{.001}\). Alternatively for just the unmodulated shorter variables apply the same argument to the sum of reduced classes at the wheel. For each fixed remaining product \(c_0\), the interval replacement therefore costs at most \(100(x/c_0)H^{-1/7}\) by prime-power removal and partial summation. The other reciprocal sums and integrals cost at most \((1+2V)^3\).

Changing variables to log sizes gives density \(1/V\) times a simplex integral at \(\xi=\log_X t\). After fixing the sum \(\sigma\) of the first three slots their integral for minimum size \(\ell>0\) is
\[
  \int_{\substack{a,b,c\ge\ell\\a+b+c=\sigma}}
    \frac{da\,db}{abc}=\frac{3}{\sigma}J(\ell,\sigma),\qquad
  J(\ell,\sigma)=
    \int_\ell^{\sigma-2\ell}\log\frac{\sigma-\ell-t}{\ell}
                   \,\frac{dt}{t}.
\]
Use \(1/(abc)=(1/ab+1/ac+1/bc)/\sigma\). The function \(J\) increases with \(\sigma\) and decreases with \(\ell\). For \(3\ell\le\sigma\), \(r=\ell/(\sigma-\ell)\), it is at most
\[
 \log\frac{\sigma-\ell}{\ell}\log\frac{\sigma-2\ell}{\ell}
       -\sum_{j=1}^{16}\frac{(1-r)^j-r^j}{j^2}
\]
by expanding the logarithm and dropping further nonnegative terms in the subtraction.

For the positive sign \(.486+y\le\sigma\le.538001\), so \(\sigma(\xi-\sigma)\ge.24855\). For the negative sign \(L<\sigma\le L+y\le.486\) and the product is at least \(.249\). Dropping the lower bound \(\eta\) only for the continuous negative integral gives the two upper bounds
\[
 I_+=\frac{\int_0^h (h-y)J(s+y,.538001)\,dy}{2w(.24855)},\qquad
 I_-=\frac{\int_0^s yJ(y,.486)\,dy}{2w(.249)} .
\]
[The rational upper sums](layer.py) on 256 cells give \(I_+<.044671,\ I_-<.005239\). For the first negative cell use \(J(y,.486)\le\log^2(.486/y)\) and integrate \(y\log^2(.486/y)\) exactly. Elsewhere use the left endpoint for \(J\), the left endpoint for \(h-y\) and the right endpoint for \(y\). To upper bound logs reduce by powers of 2 and use the first ten terms of \(2\operatorname{atanh}((x-1)/(x+1))\) plus \(10^{-9}\) on \([1,2]\). Its omitted tail is at most \(2(1/3)^{21}/(21(1-1/9))\). This proves
\[
     C_+<.04468\,|J_i|/V,\qquad C_-<.00524\,|J_i|/V                  \tag{5}
\]
with room for the replacement errors.

## 5. From the exact shift to an upper bound for each pair

For \(i\ne j\) let \(P_{ij}\) be \(P\) with the divisibility indicators of both marked labels set to zero. Every prime tested in \(P\) is below \(X^\eta\), so \(P=P_{ij}\) whenever both marked values are eligible. For signs \(e,f\in\{+,-\}\), nonnegativity gives
\[
 \langle B_i^e B_j^f\rangle
   \le \frac1{N_0 I^k}\sum_n P_{ij}^2 V_e(T_i) Z_f(T_j).
\]
This is where the equation \(c_iT_i-c_jT_j=h_i-h_j\) matters. For every tested divisor \(u\mid T_j\) coprime to \(W'\), the actual product \(q_1q_2q_3p=T_i\) belongs to the single class \((h_i-h_j)\overline{c_i}\bmod u\). The class is a unit because all prime factors of each difference and each \(c_i\) divide the fixed slope modulus. The corresponding statements hold for all ordinary labels in the expansion of \(P_{ij}^2\). Two different labels demanding the same prime are incompatible. Thus every compatible assignment puts \(T_i\) in a reduced class modulo \(m=F_0 q\), with \(F_0=(D_{\rm slope}/c_i)W\), where \(q\) is squarefree, coprime to \(W'\), and
\[
 q\le X^{.025+.465+.006},\qquad m\le Q .
\]
Each upper prefix has product below its level. At an even final step its last two primes have product at most the square of the penultimate one. The extra selected prime in (3) has exponent below .006.

By the row expansion in [G39 Price](../../../g39/Price.md), for fixed \(q\) the total absolute coefficient is at most \(100(1+V)^{2k}(10^9 k)^{\omega(q)}\), bounded by \(100(1+V)^{2k}\tau(F_0q)^{2k+1}\). Indeed each prime has at most \(k\) owners and at most four choices for membership of the two rows, with a factor at most \(2^{\omega(q)}\) for marking the extra prime in (3). Every retained sieve list is determined by its product. Therefore (4) replaces all the counts by \(C_e/\varphi(F_0q)\), at cost below \(e^{-.2 A_0}\) after normalization, using \(x/N_0\le5000D_{\rm slope}W\) and the scale inequalities of Removal.

Recombine the terms with multiplier \(1/\varphi(q)\). This is the expectation for independent residues over tested primes avoiding the root of \(i\), since each allowed owner has probability \(1/(p-1)\). The arithmetic main term is precisely \(C_e\,\mathbb E_i(P_{ij}^2 Z_f)/(N_0 I^k\varphi(F_0))\). This recombination follows the character average. There is no independence assertion for two prime factorizations at a common \(n\).

## 6. Computing the short upper costs

For \(M_2=I^{k-2}J^4\) the two-blank-row comparison in G39 Price (15) gives \(\mathbb E_{ij}(P_{ij}^2)\le(1+10^{-8})M_2\), where the residues avoid both marked roots. Only its upper half is needed. It follows by dropping the row cutoffs on the matched nonnegative reference terms and paying \(\prod_{p>Z}(1+10(k+1)^2/p^2)-1\) for the remaining terms.

In \(\mathbb E_i\) condition on the indicators at \(j\). At a hit of \(j\) every ordinary root must be absent. The nonnegative square conditional there costs at most the two-blank expectation times a factor \(t_p=(1-(k-2)/(p-2))^{-1}\) per hit within the range of the polynomial, by conditioning on the same absence under \(\mathbb E_{ij}\). Outside put \(t_p=1\). Since \(Z_f\) is nonnegative, multiplying the hit weights by \(t_p\) and renormalizing gives new probabilities \(1/(p-k+1)\) within that range and \(1/(p-1)\) above. The normalizing product is at most \(\exp(\sum_{p>Z}4k/p^2)<1+10^{-10}\).

Apply the upper half of [G39 Sieve (L2)](../../../g39/Sieve.md) to (3) under these probabilities. Its hypothesis (L1) follows as in G39 Price from [Rosser and Schoenfeld, Theorem 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf), since changing each probability from \(1/p\) changes the logarithm of a factor by at most \(4k/p^2\), all active primes exceed \(Z\), and removing primes improves (L1). The avoidance product through \(X^r\) is at most
\[
               \frac{(1+10^{-8}) e^{-\gamma}}{\rho V r}
\]
for all \(s/2\le r\le s+h\), even on omitting the reservation and one selected prime above \(X^\eta\). This uses \(p_*>k^2\) if present. For \(\lambda=.465/r>7\), the normalized sieve expectation is below 1.0009. To see this, the lower sieve is pointwise bounded by the no-hit indicator so (L2) gives \(f(\lambda)\le1+10^{-8}\). Subtracting the defining delay equations gives \(F(\lambda)-f(\lambda)=2e^\gamma D(\lambda-1)/\lambda\), where \(D=1\) on \([0,1]\) and \(uD(u)=\int_{u-1}^uD(t)\,dt\) above 1. This gives \(0\le D(u)\le1/\lfloor u\rfloor!\) by monotonicity and induction. Use \(e^\gamma<2,\ e^{-\gamma}<.562\) (for the latter \(\gamma\ge \sum_{j=1}^{1024}1/j-\log1025\) suffices).

For the singleton in (3) the selected prime is above the polynomial, so it costs exactly \(1/(p-1)\). Using the unmodulated estimate as in §4 and partial summation,
\[
 \sum_{\eta<x_p<s/2}\frac{x_p}{(p-1)(s-x_p)}
 \le \int_\eta^{s/2}\frac{du}{s-u}+10^{-9}<\log 2.
\]
Indeed the error from replacing \(1/(p-1)\) by \(1/p\) is at most \(2/(X^\eta-1)\). The logarithmic derivative with respect to the prime of the remaining weight \(x_p/(p(s-x_p))\) has absolute value at most 2 after multiplication by that prime, giving partial summation error below \(100V^2 H^{-1/7}\). Thus, including both the row and normalization factors, the upper costs multiplying \(M_2/(\rho V)\) are
\[
 \begin{aligned}
 U_+&=.563\,\log((s+h)/s)/w<2.095,\\
 U_-&=.563\,(1+2\log 2)/w<2.986 .
 \end{aligned}                                                       \tag{6}
\]

## 7. Combining the signs

Use \(|J_i|=N_0F_0\), \(\varphi(F_0)=\rho F_0\), \(M_2/((\rho V)^2I^k)=d^2\). By (5) and (6), for opposite signs put the negative profile on the four-prime side. Uniformly over distinct ordered labels this gives
\[
 \begin{aligned}
 \langle B_i^+ B_j^+\rangle&<.09361d^2,\\
 \langle B_i^- B_j^-\rangle&<.01565d^2,\\
 \langle B_i^+ B_j^-\rangle,\ \langle B_i^- B_j^+\rangle&<.01098d^2 .
 \end{aligned}
\]
The errors \(e^{-.2 A_0}\) fit the rounding since \(d=T/k\). For each label the sum of the positive kernel coefficients over all labels is \((k/11)(10/7)\) before removal of the diagonal. The sum of the magnitudes of the negative coefficients is the same. Drop the terms contributing with a negative sign to get
\[
 \operatorname{Off}(B)/T
   < (36/11)(10/7)(.09361+.01565+2\cdot.01098)<.614 .
\]
This proves (1). A sufficient remaining signed bound is
\[
 \left\langle\sum_{i\ne j} A_{g_j-g_i}\left(
  2B_i(R_j-B_j)+(R_i-B_i)(R_j-B_j)\right)\right\rangle\le.066T .
\]
This still includes products with one large-prime four-factor value. There is no reason given here for discarding these cross terms.

## Reproduction and limits

From this directory use the verified single-core, non-root worker.

    bash ../../../g41/wide.sh - < layer.py > layer.log

[The output](layer.log) verifies the directed bounds by rational arithmetic. It does not check the analytic proof. The exploratory scripts integrate continuous single-label densities and trial upper prices only. They are not used for the inequalities above.
