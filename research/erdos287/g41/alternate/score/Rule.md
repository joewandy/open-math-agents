# A score that agrees with a short divisor sum through three factors

We use the actual G41 forms $T_i(n)$, the prime-hit groups $g_i$, the [common reservation](../reserve/Removal.md), the original short weight $P^2$ and $k=11\cdot2^{4079}$. For each eligible maximum write $V=\log X$, $N_0=.002X/W$, $d=J^2/(\rho V I)$, $T=kd\in[35,36]$. Let $\langle H\rangle$ denote the sum of $P(n)^2H(n)$ over the sample, divided by $N_0 I^k$. See [the scale bounds](basis/prior/Products.md), [the progressions](basis/Interval.md) and G41Return.lean. The following statements concern this particular construction. The numerical and analytic arguments need independent review.

## The rule

Take $L=.474,\ s=.012,\ w=L-2s=.450,\ \eta=10^{-8}$. Write $x_p=\log_X p$ and
$$
 g(x)=\max(0,\min(1,(x-s)/w)).
$$
A number is eligible for the composite terms if squarefree and all its primes exceed $X^\eta$. The [Lean definition](Bridge.lean) of $F(t)$ is as follows.

* A prime has score 1.
* For an eligible product of two primes, score $g$ at the smaller log size.
* For an eligible product of three primes, require every pair product to exceed $X^L$. The score is $\max(0,\sum g(x_p)-2)$ when that holds, and zero otherwise.
* All remaining numbers have score zero.

On our interval the total log size belongs to $[1,1+.000001/k]$. In particular the larger of two factors has $g=1$, which explains the equivalent two-factor expression in Lean. Every score lies in $[0,1]$. This new test can be used at any nonnegative scores with value one on primes. The score need not be a divisor square.

## Exact support of the difference

Use the short polynomial
$$
 D(t)=\sum_{\substack{a\mid t,\ a\le X^L\\ a\ {\rm squarefree},\ p\mid a\Rightarrow p>X^\eta}}
 (-1)^{\omega(a)}\left(1-\sum_{p\mid a}g(x_p)\right).
$$
Let $R(t)$ be $-D(t)$ on eligible numbers with at least four prime factors and with every factor at most $X^{.526001}$, and zero elsewhere. On eligible inputs the proxy in Bridge.lean sums over the identical divisors since squarefreeness and roughness are automatic. Then
$$
 F(t)=\mathbf1_{\rm eligible}(t)D(t)+R(t). \tag{1}
$$
Here a prime in the sample is automatically eligible. To prove this, if the full product of the primes other than the largest is at most $X^L$, the largest exceeds $X^L$. Every subset of the others occurs and there are no other terms. An alternating subset sum of an affine function vanishes with at least two free bits. With one bit it gives exactly $g$ of the smaller prime, and with none it gives 1. The same argument covers every number containing a prime larger than $X^{.526001}$, since the total log size is below $1.000001$.

For three factors whose two smallest log sizes have sum greater than $L$, only singleton and empty selections remain. The expression is $\sum g-2$. To see why it is nonnegative, order the sizes $a\le b\le c$. When $c\ge L-s$, use $g(a)+g(b)\ge1$ by monotonicity and symmetry about $L/2$. When $c<L-s$, all three are in the linear segment since $a+b>L$. Then $\sum g\ge (1-3s)/w>2$. The remaining eligible inputs are exactly where the definition subtracts $D$. This proves (1).

A further exact cancellation is useful. If the least size $u\le s$, pair selections using that prime with those omitting it. Since $g(u)=0$, a nonzero difference requires a product of other primes of log size in $(L-u,L]$ with a nonzero coefficient. A singleton there would have $g=1$. Hence the product needs at least two primes. For four factors it uses exactly two and the remaining fourth factor has size at least $1-L-u\ge.514$. This statement does not discard any signed contribution on the boundaries. [identity.py](identity.py) tests (1) and this cancellation separately.

## The signed quantity

For label scores $f_i(n)$ let $Y_j=\sum_{i:g_i=j} f_i$. The cyclic energy is
$$
 E(Y)=\frac1{308}\sum_{j\bmod 11}\left(\sum_{r=0}^{10}a_rY_{j+r}\right)^2,\quad
 a=(16,1,-1,-4,-2,-2,-2,-2,-4,-1,1).
$$
Put $A=(308,66,-11,-110,-55,-44,-44,-55,-110,-11,66)/308$. Direct expansion gives
$$
 {\rm Off}(f)=\Big\langle E(Y)-\sum_i f_i^2\Big\rangle
  =\left\langle\sum_{i\ne j} A_{g_j-g_i} f_i f_j\right\rangle .
$$
The diagonal must be subtracted at the label level. These ordered pairs include distinct labels in the same group. Only the following estimate remains unproved in the new paper argument.
$$
 \boxed{ {\rm Off}(R) \le .680\,T . }\tag{2}
$$
In particular this is a target for actual simultaneous values, with $c_iT_i-c_jT_j=h_i-h_j$. No independence between them has been assumed.

For the comparison of nearby and more distant groups, let $M_r$ be the bracketed sum of $R_iR_j$ over distinct labels with directed group difference $r\bmod 11$. Reversing the pair gives $M_r=M_{11-r}$. Then (2) is equivalent to
$$
 .7M_0+.3M_1-\left(.05M_2+.50M_3+.25M_4+.20M_5\right)\le .476 T .
$$
This identity is exact even if some products are negative. It is derived from the coefficients, not from an assumption that all distances have the same arithmetic distribution.

## Why the bound would suffice

In the absence of the desired separation all occupied groups fit in a cyclic triple. Completing squares with the [eleven coefficients](Circle.lean) bounds every such triple by
$$
 \frac3{11}\sum_jY_j+ E(Y)/16+5.627 .
$$
The price of the energy was $1/14$ in the prior rule. Reoptimizing it for this score allows a larger joint term. [The filtered transfer](../reserve/Removal.md) gives paper bounds
$$
 \langle\sum F_i\rangle\le2.491T,\quad
 \langle\sum F_i^2\rangle\le1.875T,\quad
 {\rm Off}(F)-{\rm Off}(R)\le.0001T .
$$
Thus (2) gives a cost before the additive constant of at most
$[3(2.491)/11+(1.875+.0001+.680)/16]T<.8391T$.
It follows that the total prime count with the same weights is at most $.8391T+5.627(1.00001)<.99999T$ for $T\ge35$, contradicting G41's one-prime estimate. The new Lean files prove this implication with the three transfer assumptions and (2) explicit. No claim is made here to bound (2) on the integers.
