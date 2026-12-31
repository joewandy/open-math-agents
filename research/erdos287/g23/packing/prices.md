# Certifying the two integrals

Inputs are the integer coefficient array, price generator and integer summation. The normalized levels for the direct sum are $n=68,\ q=4,\ \delta=q/n$. The first three **labeled** slots starting at the largest bin, or all the slots if fewer, are each split into 20 equal subintervals. Positions with the same bin are assigned labels before subdividing. This matters when the third position is tied with the fourth. All the labeled permutations are included in the integrals, with the factorial divisor in [(2)](count.md). Slots after the third stay at their original bin width.

## Available exponent for a subcell

Here are the exact rules used in levels.cpp. For the empty tuple use $v=3/5$. For a nonempty tuple sort the lower endpoints and the upper endpoints separately in decreasing order. They bound the order statistics at every point of the cell. For the first three positions write these bounds as $[a,A],[b,B],[c,C]$, padding absent positions by $[0,\delta]$ for the purpose of this test only. The padding covers the largest remaining sieve slots. Write

```math
\Phi(s,t)=\min((1+s)/2,1-3t/2).
```

Begin with $v=\max(4/7,\Phi(a,A))$. If $A\le1/4$, include the following additional candidates in the maximum.

* $\Phi(b,B),\ \Phi(a+b,A+B),\ \Phi(a+b+c,A+B+C)$.
* $w=\min((5-3C)/8,1-2B)$ if $2w>1+A$.
* $u=\Phi(a+c,A+C)$ if $u>A+2B+C$.
* The last two rules with the first and second intervals exchanged.

Finally discard the level and set $v=0$ unless

```math
\sum_{i<j}T_i+2T_j\le v
```

at each marked position $j$, where $T_i$ are the sorted upper endpoints.

These rules give lower bounds for the admissible exponents in [Pascadi, (5.7)–(5.8) and Proposition 5.5](https://arxiv.org/pdf/2505.00653v2#page=28) after arbitrarily small level losses. Indeed $\Phi$ bounds his single-variable expression on an interval. The strict tests in the last two rules give room for the small parameter in the gated maxima, with $w$ reduced by at most twice that parameter. For the $4/7$ candidate when needed, the support condition gives $t_1\le 2/7$. If $t_1\ge1/7$, its single-variable expression is at least $4/7$. Otherwise $t_3\le t_2\le t_1<1/7$, and the first gated maximum gives at least $4/7$ in the limit. To see uniformity near $1/7$, if the gate for $w$ closes at parameter $\sigma$, then $(1+t_1)/2$ is at least $4/7-4\sigma$. The support margins and the use of these rules are addressed in the distribution proof.

All exponents in this calculation are exact multiples of $1/(56\cdot68\cdot20)$. No numerical rounding is needed for the comparisons. A zero $v$ gives zero on a negative contribution. A positive coefficient on a tuple with even one discarded subcell is forbidden by the verifier.

## Enclosing the linear-sieve functions

Write $U=e^{-\gamma}F,\ D=e^{-\gamma}f$. Let $A(s)=sU(s),\ B(s)=sD(s)$. Then

```math
A(s)=2\ (s\le3),\quad A'(s)=D(s-1)\ (s>3),\qquad
 B(s)=0\ (s\le2),\quad B'(s)=U(s-1)\ (s>2).
```

Both integrated numerators are nondecreasing. Also $U>D$ for finite positive arguments. Indeed $R=A-B$ equals 2 up to 2, and $(s-1)R(s)=\int_{s-1}^s R(t)\,dt$ for $s\ge2$ by differentiation and the initial value. This excludes a first zero. Hence $U$ is decreasing and $D$ increasing from its zero plateau, by the differential equations. At a first loss of strictness after the starts, $D(s-1)<U(s)$ and $U(s-1)>D(s)$ follow from the preceding monotonicities and the strict gap, giving the required derivative signs.

Use grid $Q=200000$ in $s$, with $P=10^{14}$ as the fixed point scale. To step $A$ from grid index $i$ to $i+1$ where $i\ge3Q$, add an enclosure for the integral of $B(t-1)/(t-1)$. For $j=i-Q$, use the lower numerator at $j$ divided by $j+1$, or the upper numerator at $j+1$ divided by $j$, with outward integer rounding. The rule for $B$ uses $A$ instead starting at $2Q$. Thus curves encloses the exact functions without a floating point calculation.

On each subcell of a marked tuple the price involves

```math
s=\frac{v-\sum_i t_i}{\delta}.
```

For a positive coefficient we need an upper average for $U(s)$. For a negative coefficient we need a lower average for $D(s)$. Replacing each logarithmic coordinate distribution $dt/t$, normalized on its interval, by the uniform law on that interval increases the coordinate stochastically. The two monotonicities make this replacement valid in both directions. Multiply by the actual logarithmic volumes after averaging.

The uniform $s$ has mean at the midpoint $s_0$ of its range and variance $\sum_i w_i^2/(12\delta^2)$ for the interval widths $w_i$. Use the values at $\lfloor Qs_0\rfloor/Q$ with outward rounding. To upper-bound the mean of $U$ add half the variance times 4, or times 1 if $s\ge2$ throughout. To lower-bound the mean of $D$ subtract half the variance times 2, or times 1 if $s\ge3$ throughout, and clip below at zero. Here is a curvature check for those Taylor bounds, with $s\ge1$ by the last support test.

* $0\le -U'(s)\le2/s^2$. For $s>3$ use $A(s)=2+\int_3^s D(t-1)\,dt\le2+sD(s-1)$. Also $0\le D'(s)\le2/s$ where differentiable for $s\ge2$.
* Below 3, $U''=4/s^3$. Above 3, $U''\le1/s+4/s^3$. The first derivative is continuous through 3.
* Above 2, $D''\ge-2/(s(s-1)^2)-4/s^2$. The derivative jumps upwards at 2, which preserves the lower Taylor inequality including when the mean is exactly 2.

For the logarithmic volume of an interval $[a,a+w]$ use

```math
\log((a+w)/a)=2\sum_{j\ge0}\frac{t^{2j+1}}{2j+1},\qquad t=w/(2a+w)\le1/7.
```

In C++ take ten terms with scaled powers rounded down at each multiplication. A power loses at most $1/(1-t)\le 7/6$ units from these multiplications and a division loses less than one more unit. The remaining tail in scaled units is at most $2P(1/7)^{21}/(1-1/49)<1$. Thus 60 units cover all losses. Divide the subcell volume bounds by opposite bounds for the whole-bin logarithmic volume, and multiply these normalized weights using outward rounding. In the final Python sum the full-bin logarithms use 18 terms at scale $10^{21}$, with no intermediate rounding of powers. The additional 37 units cover all truncated terms and the remaining tail. The first check gives $\mu<3.034598$. The separate calculation integrates against the distribution of a sum of uniform variables directly. It gives $\mu<3.032293$.

## The negative part

Write $t_i=(j_i+y_i)/n$ for a profile with $r$ factors and put $m=n-\sum j_i$. Only $0<m<r$ gives positive slice volume. The integral without the factor $E_\lambda$ in [(3)](count.md) is

```math
\frac{n}{\prod_j m_j!}\int_{\sum y_i=m,\ 0\le y_i\le1}
           \frac{dy_1\cdots dy_{r-1}}{\prod_i(j_i+y_i)} .
```

The volume without the integrand is
$\sum_{i<m}(-1)^i\binom ri(m-i)^{r-1}/(r-1)!$
by inclusion-exclusion on the simplex. The integrand is convex, since its logarithm is convex. Each slice vertex has $m$ ones and all other coordinates zero. Indeed any fractional point has at least two fractional coordinates and can be split by varying them in opposite directions. For a uniform slice point average first over coordinate permutations, which preserve its distribution. After expressing the point as a convex combination of vertices, this bounds its permutation-averaged integrand by the average over **all** vertices. That average is

```math
\frac{[z^m]\prod_i(j_i+1+j_i z)}{\binom rm\prod_i j_i(j_i+1)}.
```

The enumeration in verify.py uses a tree of sorted marked subtuples and the binomial multiplicities for all repeated entries. It finds $120290$ nonzero-volume slices including $42009$ with negative signed value. It proves $\nu<0.042058$. The [independent audit](../packingnu/README.md) uses a finer enclosure and gives $\nu<0.04186743$.

Combining the two elementary price bounds gives $\mu+3.334\nu<3.175$. The independent integrations also give

```math
\mu+3.334\nu<3.032293+3.334\cdot .04186743
                =3.17187901162<3.172 .
```

Neither calculation verifies the transfer of the continuum inequality to primes.
