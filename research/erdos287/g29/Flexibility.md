# A late exact sum for almost every maximum in six subintervals

**Written proofs for review.** A flexible integer $M$ admits an exact sum of distinct unit fractions ending at $M$ with first denominator at least $M/3$. In each of the two pieces beside the G24 band and the interval at $2^{44497}$, more than **99.562%** of the integers are flexible. Even in each thin extension above G23's three old upper endpoints, more than **99.18%** are flexible. [The exclusion theorem](Theorem.md) applies at every one of these integers, for every start. These are proportions of all integers in each indicated interval, including unattainable maxima. The intervals are defined by the [historical comparison](Theorem.md#historical-comparison-with-g23-g24-and-g27).

We use [G28's endpoint construction, §§1–2](../g28/Optimal.md) and [the reserves and exact crossing](../g28/d/Return.md). These are written arguments, including the prime estimates of [Rosser and Schoenfeld, (3.6) and Theorem 4](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). The proof uses no estimate on missed pairs and assumes no pattern of neighbouring primes. No part of the Lean exclusion depends on these arguments. The [Lean comparisons](lean/G29Audit.lean) concerning exceptional counts take a bound as a hypothesis.

## A named family, independent of the count estimate

Let $[X,Y)$ have integer endpoints, $X\ge2^{17000}$, $Y\le3X$, $w=Y-X\ge X/10000$. Write $n=\lfloor\log_2 X\rfloor$ and

$$
          B_n=2^{\lfloor n/3\rfloor}3^{\lfloor n/5\rfloor}5^{\lfloor n/8\rfloor}.
$$

Every $M=aB_n$ in this interval has an exact sum with **first denominator exactly $M/3$**. One can also realize a sum starting at or above $\lceil.36M\rceil$.

Indeed $2^{.91n}< B_n<2^{.954n}$. Use $2^{3/2}<3<2^{8/5}$, $2^{9/4}<5<2^{12/5}$ and a loss below 5 bits from the floors. Each prime-power block is at most $2^{n/3}$. Hence $a<6\cdot2^{.09n}$ and even $a2^{n/3}<\sqrt X$. Every full prime power dividing $M$ is therefore at most $\lfloor\sqrt M\rfloor$, including when a prime divides both factors of $aB_n$. Thus $M$ and $M/3$ divide $Q_M=\operatorname{lcm}(1,\ldots,\lfloor\sqrt M\rfloor)$.

For fixed endpoints $M/3,M$ the log ratio is $\log3$ in the required central range, $\log M\ge11730>4800$, and both endpoints are free of the short rows. Take the empty selection on every short row, without other prescriptions. [G28's return theorem](../g28/d/Return.md#statement) gives the first assertion. For the later start use G28's single seed $\{M\}$ on this grid and its tail construction at $\lceil.36M\rceil$. Neither construction requires coverage.

There are exactly $\lfloor(Y-1)/B_n\rfloor-\lfloor(X-1)/B_n\rfloor$ such integers, at least $\lfloor w/B_n\rfloor\ge2^{766}$. Indeed $w/B_n>2^{.046n}/10000$. This applies separately in each of the six pieces. [The integer checks](controls/audit.txt) include each actual step and count in bits. This family alone proves existence without using an estimate for most maxima.

## A shorter interval form of G28's count

An estimate on a [whole doubling interval](../g28/Reach.md) can exceed the width of a thin binary extension. Keep the actual width in the prime count instead. Let $X,Y,w$ be as above, $L=\log X$ and

$$
 H=5\cdot10^{11}(L+2)(\log(L+2))^6,\qquad h=\log H,\qquad A=L-h.
$$

Let $E$ count **all** integers of $[X,Y)$ without a late exact sum, including those with no sum at all. We claim

$$
  E\ \le\ \frac{1+h}{A}\left(w+\frac{2X+w}{2A}\right)
     + H\left(1+\sqrt{3X}\,(L+2)/\log 2\right).                    \tag{1}
$$

To see the reduction, if $M\mid Q_M$ use the seed above. Otherwise $M=Kp^e$, where the full power $p^e>\sqrt M$ is unique and $p\nmid K$. For $K>p$, G28 takes $K$ and the largest positive $j<K$ congruent to $-K\bmod p$, with $j\ge K/3$. If $K<p$ and $K\ge H$, use the [rectangular reserve](../g28/d/Return.md#a-rectangular-set-in-each-long-row) on the row with $k=K$. Its conditions hold since $p>k$, $\log M<L+2$, $p^e>\sqrt M$ and no sites have been erased. It supplies $-1/K\bmod p$ using indices strictly above $K/2$ through $.9K$. Add $K$. Both cases give a single top row with zero inverse sum and all indices at least $K/3$. For $K>p$ only unit indices are selected. At each remaining power $d=p^i>\sqrt M$ below $p^e$, $k=M/d\ge2p$. Pick at most one unit index in $[k-p,k)$ to cancel the next digit, taking none for zero. The additional denominators are at least $M/2$. This gives a grid seed, which the endpoint construction extends without lowering the start below $M/3$. The case $K=p$ contradicts fullness of $p^e$. Consequently **only $K<H$ needs counting**.

For $e=1$ and fixed $K$, consider primes in $[X/K,Y/K)$. Each contributes at least $A$ to the sum of log primes. With $\vartheta(v)=\sum_{p\le v}\log p$, charge one possible lower endpoint and overcount the upper one. The inequalities $|\vartheta(v)-v|\le v/(2\log v)$ for $v\ge563$ apply since $X/K>\exp(A)$. Thus the number is at most

$$
  1+\frac{\vartheta(Y/K)-\vartheta(X/K)}{A}
  \le 1+\frac{w+(X+Y)/(2A)}{KA}.
$$

Sum using $\sum_{1\le K<H}1/K\le 1+h$. For $e\ge2$ overcount all integer bases up to $\sqrt{3X}$ and exponents up to $(L+2)/\log 2$. This proves (1), including all rounding units.

### Uniform margins

At $L=11730$, $h<27+9.4+6(2.25)<50$. For larger $L$, $h'=(1+6/\log(L+2))/(L+2)<2/L$. Hence $A>11680$ and $(1+h)/A$ decreases, since $h'(L+1)<1+h$. The second term of (1) is less than $10^{-11}X$. Indeed $H<(L+2)^6$ at the initial point by $h<50$ and $\log(11732)>9$, and the logarithmic derivative preserves the inequality. Divide by $X$ and bound by $4(L+2)^7e^{-L/2}$, decreasing and already below $10^{-11}$ at the initial point.

Thus if $X/w\le b$, the exception fraction satisfies

$$
 \frac Ew <
 \frac{51}{11680}\left(1+\frac{2b+1}{23360}\right)+\frac b{10^{11}}.
$$

For $b=10,1000,10000$ this is below $0.00438,0.005,0.00820$, respectively. The [arithmetic audit](controls/audit.py) checks the rational margins and the six actual intervals. This is a bound on counts of distinct integers. It does not identify every exceptional integer.

## Application to the actual intervals

Use $[6170d+1,12196d)$, $[12220d+1,14561d)$ and $[2^{44497},U_{44497}+1)$ with $b=10$. For each of the three older binary scales use $[V_n+1,U_n+1)$ with $b=10000$. Each satisfies $Y\le3X$. With the notation in [the main theorem](Theorem.md), the number $J$ having both properties among the six pieces satisfies

$$
   J > .99562\,(8367d-2+U_{44497}-2^{44497}+1)
        + .9918\sum_{n\in\{19937,21701,23209\}}(U_n-V_n).
$$

In particular more than $0.99562(6026d-1)$ integers in $[6170d+1,12196d)$ have both properties. Divide by $12196d-R-1$ to obtain **more than 49.19%**. The check [localShare](lean/G29Audit.lean) separates the improved arithmetic implication from its analytic premise.

This use of density concerns the existence of an exact sum with a late start **inside an already located interval of exclusions**. It supplies no adjacent omissions at a scale where none have been proved.
