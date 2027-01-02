# A continuous version of the remaining joint question

**Research lead.** Keep the [140-factor estimate](OneLargeCount.md) and the [paired estimate](Paired.md) unchanged. On the unpriced pairs, one can remove the sharp cutoff on every selected divisor at negligible cost even on the actual shifted sample. This leaves products of functions on individual prime factors. The two-label cancellation they need is open. No bound on the unsmoothed central sum follows from this note alone.

## 1. Replacing the cutoff

Use \(\eta=10^{-8},\ L=.474,\ w=.450,\ \epsilon=10^{-70}\). Let \(\phi\) equal 1 on \([0,L]\), decrease linearly to zero on \([L,L+\epsilon]\) and vanish above that interval. In the remainder replace \(1_{\log_X d\le L}\) by \(\phi(\log_X d)\), keeping the eligibility, factor count and largest-prime conditions on \(t\) exactly. Call the new value \(R'(t)\). On their common allowed inputs,
\[
 |R(t)-R'(t)|\le \sum_{d\mid t}1_{L<\log_X d\le L+\epsilon}.
\]
Indeed \(0\le\sum_{p\mid d}g(x_p)\le(L+\epsilon)/w<2\) for any marked divisor in either sum.

Take **any** subcollection of the central ordered pairs, even one depending on the actual simultaneous values. In its signed sum the absolute error from replacing both remainders is below \(10^{-18}T\). To prove this, expand the difference into \((R_i-R_i')R_j+R_i'(R_j-R_j')\) and take absolute values. Keep the condition \(4\le h\le139\) on the number of prime factors of the difference side. Use the second-side majorant of OneLargeCount with short divisor level \(L+\epsilon\). It still costs less than \(3\cdot10^{15}\) in prime units since the total exponent is at most \(.4991+\epsilon\) before the fixed class.

On the difference side take the ordered \(h\)-prime tuples of §1 there, now with multiplier \(1/h!\) and weight
\[
 \sum_{j=1}^{h-1} {h\choose j}\,
           1_{L<x_1+\cdots+x_j\le L+\epsilon}.
\]
Summing over all orders accounts for every divisor in the indicated interval on squarefree inputs. The empty and full selections never contribute. This is a nonnegative upper count, so repeated-prime tuples can be included. The distribution argument of §2 there applies. For each \(j\) the extra product boundaries are at \(B=X^L,X^{L+\epsilon}\). With box ratio \(1+\delta,\ \delta=e^{-2V^{.1}}\), their straddling boxes have at most \(10 h\delta B\) possible first products and \(2x/B\) remaining products. Their order multiplicities \(j!(h-j)!\) cancel the factor \({h\choose j}/h!\). The extra factor \(h\) for summing \(j\) fits the same error allowance. The endpoint replacement in §3 similarly costs below \(10^{-45}|J_i|/V\), since the extra restrictions are single product intervals and \(h<140\). These comparisons use the same omitted-prime convention.

In the log-size integral at fixed total \(\xi\), eliminate one variable outside the first \(j\), integrate one of the first \(j\) over an interval of length at most \(\epsilon\), and bound their two reciprocal factors by \(\eta^{-2}\). The remaining integrals cost at most \(18^{h-2}\). Summed over \(j,h\), the density in prime units is bounded by
\[
 \eta^{-2}\epsilon\sum_{h=4}^{139}\frac{2^h18^{h-2}}{h!}
      <10^{-38}.
\]
Thus the arithmetic comparison of OneLargeCount §4 gives the stated error with room to spare, by \(2\cdot36\cdot(2\cdot10^{-38})\cdot(3\cdot10^{15})<10^{-18}\). This step addresses the actual sample before any oscillatory estimate.

## 2. An ordinary real integral of products

For \(\tau\in\mathbb R\) write \(z_p=e^{i\tau x_p}\) and
\[
 K_\tau(t)=\prod_{p\mid t}(1-z_p)+
     \sum_{p\mid t}g(x_p)z_p\prod_{q\mid t,\ q\ne p}(1-z_q).
\]
For eligible values with the remainder's original support restrictions,
\[
 R'(t)=-\frac1{2\pi}\int_{\mathbb R} \Phi(\tau)K_\tau(t)\,d\tau,\qquad
 \Phi(\tau)=\frac{e^{i\tau}-e^{-iL\tau}}{i\tau}
                 \frac{1-e^{-i\epsilon\tau}}{i\epsilon\tau}.
\]
To verify the sign, expanding the products gives coefficient
\(\mu(d)(1-\sum_{p\mid d}g(x_p))\) at \(e^{i\tau x_d}\). The transform is the one for the convolution of the indicator of \([-1,L]\) with the uniform density on \([0,\epsilon]\). Directly, the inverse integral at \(u\ge0\) is
\[
 (|u+1|-|u+1-\epsilon|-|u-L|+|u-L-\epsilon|)/(2\epsilon)=\phi(u).
\]
For this evaluation use
\(\int_0^\infty (1-\cos(vt))t^{-2}\,dt=\pi|v|/2\), obtained by inserting \(t^{-2}=\int_0^\infty r e^{-rt}dr\) and first integrating in \(t\). The bound \(|\Phi|\le\min(2,2/|\tau|,4/(\epsilon\tau^2))\) gives absolute integrability. Only a scalar Fourier integral is involved.

The utility of the product form is that each unmarked prime on a complete simplex has a harmonic absolute cost below 25 in place of the trivial 36. Indeed the periodic function \(f(t)=2|\sin(t/2)|\) has mean \(m=4/\pi\) and the primitive of \(f-m\) from zero has absolute value at most \(m\). On \([0,\pi]\) that primitive is nonpositive by monotonicity, and lies above \(t^2/\pi-mt\) by concavity of sine. Reflection handles the rest. Hence
\[
 \int_\eta^{.526001}|1-e^{i\tau x}|\frac{dx}{x}
       \le m\log(.526001/\eta)+2<25 .
\]
For the error above the mean, the part with \(|\tau|x<m\) is nonpositive. Integration by parts from any lower endpoint at least \(m\) in the scaled variable costs at most 2.

This last inequality applies to a free prime integral. It gives no independence of the two actual products. After expanding \(R'_i R'_j\), the unresolved task is still to average the two complex products with the signed group coefficients, the support restrictions and \(c_iT_i-c_jT_j=h_i-h_j\) intact. Treating individual divisors as unrelated positives loses the cancellation that the displayed product preserves.
