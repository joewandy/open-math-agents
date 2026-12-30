# What proportion of maxima can this method reach?

**Very few, even if the cofactor is allowed to grow.** This paper bound applies to the endpoint obstruction itself. It is independent of how one searches for examples. It does not say the other maxima admit covers.

Let $X\ge2^{17000}$ be an integer, $L=\log X,\ \ell=\log L$, and

$$
                    H_+=5\cdot10^{11}(L+1)(\log(L+1))^6 .
$$

In the half-open interval $[X,2X)$, count each integer once. By [Optimal](Optimal.md) the following conclusions hold, subject to its stated analytic inputs.

| What the endpoint alone can rule out | Upper bound on the number | Fraction of all $X$ integers |
|---|---:|---:|
| No exact sum, or every exact sum starts below $N/3$ | $1.02 X(1+\log H_+)/L$ | less than 0.5% |
| An exact sum exists but every one starts at or below $N/\mathrm e^2$ | $1.02 X(1+\log(1.47H_+/L))/L$ | less than 0.4% |

The second row includes every qualifying pair from the endpoint test with **any** cofactor. Its bound is $O(X\log\ell/L)$. The first row is $O(X\ell/L)$. These are upper bounds, without a matching count assertion. For a fixed finite collection of $K,p$ the count is even bounded on each doubling interval, since each power progression contributes at most one. The [spacing theorem](Endpoints.md) and the zero-density conclusion are consistent.

## Effective proof

Write $N$ for the candidate maximum. If $N\mid Q$ for the square-root grid of [Optimal](Optimal.md), it admits a start at least $N/3$. Otherwise let $p^e$ be the full power in $N$ above the square root and $K=N/p^e$. If $K>p$, the two-cofactor argument there also supplies a start at least $N/3$. For $K<p$, a single anchored mask with no cofactor below $K/3$ suffices. If $K\ge H_+$, take the [rectangular reserve](d/Return.md#2-two-reserves-that-avoid-the-pins) on this row with $k=K$. The hypotheses $p>k$, $p^e>\sqrt N$ and $k\ge5\cdot10^{11}\log N\,(\log\log N)^6$ hold. All its cofactors are between $.5K$ and $.9K$. Use it for the target $-1/K\bmod p$ and include $K$. Hence either obstruction requires $K<H_+$.

For $e=1$ in the second row of the table, also $K\ge L/1.47$, by [the compulsory omission test](background/alternate/README.md#why-we-can-use-the-same-prime-several-times) at the maximum itself. For each fixed $K\le H_+$ the number of candidate primes is at most

$$
      1+\frac{\vartheta(2X/K)-\vartheta(X/K)}{\log(X/K)}
             \le 1+\frac{1.013 X}{K L}.
$$

Use $\log(X/K)\ge L-6\log(L+1)>.988L$ and [Rosser and Schoenfeld's theta bound](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). The coefficient is at most $(1+1.5/(.988L))/.988$. For $e\ge2$ overcount by all integer bases through $\sqrt{2X}$ and exponents through $(L+1)/\log2$. The entire cost including the rounding unit for $e=1$ is at most

$$
             H_+(1+\sqrt{2X}(L+1)/\log2)<.001 X/L.
$$

This uses $H_+\le(L+1)^6$ and exponential decay. Summing $1/K$ on the two ranges gives the displayed table. At $L\ge11730$ the two fractions decrease with $L$, by direct differentiation. At the lower end use $\log(5\cdot10^{11})<27,\ \log(11731)<9.4,\ \log9.4<2.25,\ \log1.47<.4$. The [rational audit](d/audit.py) checks the margins.

In particular the same upper fractions hold within **each complete doubling interval** in either remaining range. A bound for a whole doubling interval should not be read as a density estimate for an arbitrarily small subinterval. At least $99.5\%$ of the original integers are attainable and admit a start at least $N/3$. Using the attainable integers alone as denominator, the second bound is at most $.004/.995$.

## A thinner possible transition

The next refinement uses the additional [G23 entropy threshold argument](background/threshold/README.md) on paper, without an effective onset. Define

$$
 C_\alpha(y)=\log\#\left\{\sum_{j\in A}1/j:
                        A\subseteq(\alpha y,y]\cap\mathbb N\right\},\quad
 I_\alpha(z)=\int_1^z C_\alpha(y)y^{-2}\,dy,\quad
 T_\alpha(s)=\frac{s\log s}{I_\alpha(\log s)} .
$$

The same letter $T$ without a subscript in [the G27 intervals](Endpoints.md#location-relative-to-g27) denotes a different constant. For $0<\alpha\le .37$, split the full initial segment into the successive intervals $(\alpha^{i+1}y,\alpha^i y]$. The number of sums is at most the product of the separate counts. Integration after the substitutions $v=\alpha^i y$, using zero counts on the log scale below 1, gives

$$
          I_\alpha(z)\le I_0(z)\le I_\alpha(z)/(1-\alpha),\qquad
          T_0(s)\le T_\alpha(s)\le T_0(s)/(1-\alpha).               \tag{1}
$$

Let $0<\alpha<1/3$ be fixed. Among attainable maxima let $A_\alpha(X)$ count those in $[X,2X)$ with $m_*(N)\le\alpha N$. Then

$$
         \limsup_{X\to\infty}\frac{A_\alpha(X)\log X}{X}
              \le \log\!\left(\frac{1.96}{1-\alpha}\right).         \tag{2}
$$

In particular the upper order is $X/\log X$ for the second row of the table.

Indeed put $s=\log(2X)$ and $T_0=T_0(s)$. By the first proof we may ignore $e\ge2$ at a cost $o(X/L)$ and take $K<H_+$, $p=N/K>2X/s^7$. For any fixed $0<\epsilon<1$, below $(1-\epsilon)T_0$ the G23 exclusion bound for the full segment rules out a nonempty mask except at $(2X)^{1-\epsilon+o(1)}$ primes. At $K\ge1.96T_0/(1-\alpha)$ the full coverage bound for $(\alpha K,K]$, after deleting $K$, provides the target $-1/K$ except at $o(X/L^A)$ primes for every fixed $A$. These statements use the uniform exceptional sets with window cap $s^7$. Even multiplying by $H_+$ costs $o(X/L)$. Only the intervening cofactor interval remains. The theta estimate on it gives $(1+o(1))X/(K L)$ possible primes per $K$. The sum of $1/K$ is the log ratio of its ends plus $o(1)$. Let $\epsilon$ decrease to zero, proving (2). This argument gives no positive lower density even on the smaller scale $X/L$.

## What is required to close the two ranges

For most $N$ a single row through $N$ is compatible with starting well above the coverage threshold. Consequently a complete proof needs information about the **other sites**. One sufficient uniform input is the following. For each remaining $N$, find $x$ with $\lceil10N/27\rceil\le x<N$ such that $x,x+1$ both belong to the compulsory set $Z$ in [Parity](Parity.md). Then both sites are absent in every exact list, and the first denominator is no larger than $x$. This uses no probability model or independent choices at the primes. Neither a count of isolated omissions nor a theorem at almost every $N$ gives that conclusion.

There is a more permissive sufficient test if these particular pairs are unavailable. In [Repair](Repair.md) test the masks, the mass bracket and the path restricted to zero misses. If for **each** remaining $N$ one proves there is no compatible word at that maximum, the proof is complete. Even one failed contact per word suffices. A satisfactory new argument would make that failure uniform by using the order or simultaneous feasibility of the contacts. No such estimate has been obtained here. Counting many hits on average, allowing the hit to move between scales, or ignoring an additive repair cost at the last edge would leave the problem open.
