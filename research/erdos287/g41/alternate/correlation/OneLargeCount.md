# A bound when either value has 140 or more distinct prime factors

Use the actual G41 sample, including the possible omitted prime of [Removal](../reserve/Removal.md). The absolute weighted charge from **all ordered pairs where at least one factor count is at least 140** satisfies
\[
 \left\langle\sum_{i\ne j}
    1_{\max(\omega(T_i),\omega(T_j))\ge140}
     |A_{g_j-g_i}R_iR_j|\right\rangle < .0003T.                       \tag{1}
\]
Here \(\omega\) counts distinct prime factors. This paper estimate includes the whole [300-total tail](../method/Many.md), and also such mixed pairs as four factors versus 140. It is an alternative to charging that tail. Do not pay twice for the overlap. Combined with [the large-prime four-by-four bound](Paired.md), it would suffice to prove a signed bound of \(.325T\) for the remaining pairs with **both** factor counts between 4 and 139, apart from the already priced four-by-four region. The needed signed cancellation in that region remains open.

## 1. Two different estimates on the same progression

Write \(Y=X^\eta,\ \eta=10^{-8},\ L=.474,\ Z_1=X^{.526001}\), and \(h_0=100000100\). Every nonzero remainder at a value \(t\) has all prime factors in \((Y,Z_1]\), is squarefree, and has at most \(h_0\) factors since \(\log_X t\le1.000001\). Its magnitude is bounded by the number of short divisors of \(t\). Indeed for each retained divisor the sum of the clipped prime scores is at most one. If there are at least two positive scores, the unclipped sum over those primes is bounded by \((L-2s)/w=1\), with \(s=.012,w=.450\). With fewer positive scores the assertion follows from clipping.

For the first value use
\[
 V_H(t)=\sum_{h=140}^{h_0}\frac{2^h}{h!}
     \#\{p_1\cdots p_h=t:\ p_\ell\text{ prime in }(Y,Z_1]\}.
\]
This counts ordered tuples and allows repetitions. At an eligible squarefree value with \(h\ge140\) the term at \(h\) gives \(2^h\), so it dominates \(|R_i|\) on the indicated event. On the second value, regardless of factor count, use
\[
 Z_H(t)=U_\eta(t)
 \sum_{\substack{b\mid t,\ b\le X^L\\ b\ {\rm squarefree}\\p\mid b\Rightarrow p>Y}}1.
\]
Here \(U_\eta\) is the same nonnegative upper prefix sieve as in [LargeFour §2](LargeFour.md), now through primes \(\le Y\) coprime to \(W'\) at level \(X^{.0001}\). It equals 1 on eligible values. Thus \(Z_H\ge |R|\).

## 2. Uniform four-slot argument with more prime slots

For \(x=\sup J_i,\ a=V^{.1},\ V=\log X\) and \(Q=X^{.4993}\), write \(C_H=\sum_{t\in J_i}V_H(t)\). The distribution bound (4) in [LargeFour](LargeFour.md) holds with \(V_H,C_H\) in place of \(V_\pm,C_\pm\). The following details track the dependence on the number of slots. In particular there is no appeal to an estimate with an unspecified constant depending on that number.

First extend [Removal (1)–(2)](../reserve/Removal.md) to endpoints at least \(Y\) and primitive conductors up to \(R_0=\exp(10^9 a)\) avoiding the same reservation. The reduced-class estimate is needed for moduli \(Wr\le\exp(2\cdot10^9a)\). In the proof there use \(V^{.6}/(4\cdot10^9)\) in the low-zero exponent, as in LargeFour §4. Every appearance of the modulus in the elementary errors still fits the same \(H^{-1/5}\) bound with \(H=\exp((\log M)^{.4})\). Indeed \(10^{12}a<V^{.4}\), \(10^{12}<V^{.001}\), and \(\log W<V^{.005}\) by the G41 scale comparisons. This gives the character estimate \(yH^{-1/6}\) exactly as before.

For each \(h\), split each prime range into intervals of ratio \(1+\epsilon\) with \(\epsilon=e^{-2a}\). The number of boxes is at most \((6V/\epsilon)^h<e^{4\cdot10^8 a}\). Any box meeting the product interval has product of upper endpoints below \(2x\), since \((1+\epsilon)^{h_0}<2\). There are no internal sorting or partial product restrictions. Decompose characters at a modulus \(m=rd\) by primitive conductor \(r\) and apply the mask of coprimality to \(d\) in each slot.

For \(r\le R_0\) the first prime variable of upper endpoint \(A\) costs at most \(AH^{-1/7}\) by partial summation, prime-power removal and the loss of at most \(2V\) primes dividing \(d\). All other slots are bounded trivially. Including the tuple coefficient and summing the moduli as in LargeFour §3 gives at most \(2^{h+1}xR_0(1+2V)^2H^{-1/7}\) per box.

For \(r>R_0\) let \(C\) be the product of upper endpoints of the remaining slots. Their convolution has squared norm at most \(((h-1)!)^2 C\). The factor \((h-1)!\) after taking the norm is absorbed by the denominator \(h!\). Thus on \(U<r\le2U\), the same [multiplicative large sieve](https://arxiv.org/pdf/1309.2730v2#page=16) gives at most
\[
 \frac{100\cdot 2^h x}{\varphi(d)}
 \left(\frac1U+\frac1{\sqrt A}+\frac1{\sqrt C}+\frac U{\sqrt x}\right).
\]
With \(A,C\ge Y,\ R_0\le U\le Q\), summing \(d\) and the dyadic blocks, including the small conductors, gives less than \(xe^{-9\cdot10^8 a}\) per box. Here \(2^{h_0}(1+2V)^{10}<e^{.01a}\). This pays for all boxes and all \(h\).

At a boundary of the total product every straddling box lies within a factor \((1+\epsilon)^h\le1+2h\epsilon\) of that endpoint. The full tuple coefficient per integer is at most \(2^h\) because there are at most \(h!\) orders. So the total mass at the boundary for that \(h\) is at most \(100\cdot2^h h\epsilon x\). Pay the full-box discrepancy plus twice the unrestricted boundary mass divided by \(\varphi(m)\). An excluded nonunit tuple has a prime above \(Y\) dividing \(m\), so replacing the unit count by the unrestricted one costs at most \(2^{h+1}Vx/(Y\varphi(m))\) per modulus. Summing over \(h,m\) gives unweighted error below \(xe^{-1.5a}\). The individual error at each modulus is also below \(2^{h_0+4}x/\varphi(m)\). Cauchy with Removal (4) at exponent \(4k+2\) gives the required weighted error \(xe^{-.3a}\) with multiplier \(\tau(m)^{2k+1}\).

## 3. Factorial saving on the first value

As in LargeFour §4, replace each prime by \(du/\log u\) in turn. The total replacement error in \(C_H\) is at most \(100h_0^2\,2^{h_0}(1+2V)^{h_0}x H^{-1/7}\), below \(10^{-26}|J_i|/V\). After taking log sizes \(x_j\) and eliminating the last variable by the total \(\xi=\log_X t\), the prime-unit density at \(h\) is
\[
 \frac{2^h}{h!}\int_{\substack{\sum x_j=\xi\\
               \eta<x_j\le.526001}}\frac{dx_1\cdots dx_{h-1}}{\prod_j x_j}.
\]
Multiply by \(\sum_j x_j/\xi=1\), cancel one denominator at a time, and eliminate that variable instead. Each integral is bounded by \(\log^{h-1}(.526001/\eta)<18^{h-1}\) since \(\xi\ge1\). Thus the total density is at most
\[
 \sum_{h\ge140}\frac{2\cdot36^{h-1}}{(h-1)!}
 \le \frac{2}{e(1-36/140)}
                 \left(\frac{36e}{139}\right)^{139}
 <1.15\cdot10^{-21}.
\]
Here \(n!\ge e(n/e)^n\) by integrating \(\log t\) from 1 to \(n\), and \(2.7<e<2.72\). The first fraction is below 1 and \(36e/139<.705\). For direct arithmetic use \(.705^{10}<.031,\ .705^9<.045,\ .031^{13}\cdot.045<1.15\cdot10^{-21}\). In particular
\[
                      C_H<1.2\cdot10^{-21}|J_i|/V .                   \tag{2}
\]

## 4. The short divisor sum on the other side

For \(i\ne j\) use the two-blank polynomial \(P_{ij}\) as in LargeFour §5. Pointwise
\[
 P^2 1_{\omega(T_i)\ge140}|R_i R_j|
                 \le P_{ij}^2 V_H(T_i) Z_H(T_j).
\]
Apply the exact shift and the reduced-class argument there, using §2 above. The auxiliary exponent is \(.025+.474+.0001=.4991\), so the entire modulus including the fixed class fits \(Q\). In \(Z_H\) every prime of the short divisor exceeds \(Y\) and all sieve primes are at most \(Y\). Their products are squarefree and each expansion product determines the two parts, so the same coefficient bound suffices.

In the resulting expectation conditional on avoidance of label \(i\), the short-divisor primes are independent of the polynomial and the roughness test. Their total factor is bounded by
\[
 \prod_{Y<p\le X^L}\left(1+\frac1{p-1}\right)
    \le (1+10^{-9})\,\frac L\eta<4.75\cdot10^7
\]
by the Mertens product estimate in LargeFour §6. For the upper sieve the parameter is \(10^4\), and its threshold \(Y\) is still far above all polynomial primes and the possible reservation. The normalization there therefore gives at most \(.563/\eta\) including the two-blank row factor and tilt, in units of \(M_2/(\rho V)\). Together the two costs are below \(3\cdot10^{15}\). Using (2) and the error \(e^{-.2a}\) from the transfer gives
\[
 \langle 1_{\omega(T_i)\ge140}|R_iR_j|\rangle
    <3.7\cdot10^{-6}d^2 .
\]
Sum over ordered pairs, allow either orientation, and use \(|A_r|\le1,\ T=kd\le36\). The cost in units of \(T\) is below \(2\cdot36\cdot3.7\cdot10^{-6}<.0003\), proving (1). This proof uses no numerical integration or new experimental input. The estimates are on paper and require independent checking.
