# A common pair in every doubling interval

All logarithms are natural. Let $X$ be an integer with $\log\log\log X\ge300$. Call an integer $M$ **safe** if every list

```math
1<s_1<\dots<s_k=M,\qquad k\ge2,\qquad \sum_i 1/s_i=1
```

of integers has a successive gap at least three. Call $M$ **late attainable** if at least one such exact list, without a gap restriction, has $s_1\ge M/3$.

**Written theorem.**

1. Inside every $[X,2X]$ there is a run of at least $.04X$ consecutive safe integers. One fixed pair $z,z+1$ is omitted through $2X$ and certifies the whole run. The run contains an attainable maximum, even without using the G28 estimate.
2. If $X\le m\le U\le1000X$ and $100m\le53U$, at least one of $m,U$ is safe. In particular for every integer $Y\in[X,1000X]$,

```math
\#\{ M\in[X,Y]\text{ safe}\}>.53Y-X.                 \tag{1}
```

3. With the separate [G28 late-attainability estimate](../g28/Reach.md), the following percentages of the original integers are **both safe and late attainable**.

| Closed interval | Denominator | Strict lower bound |
|---|---:|---:|
| $[X,2X]$ | $X+1$ | 5.9% |
| $[X,10X]$ | $9X+1$ | 47% |
| $[X,100X]$ | $99X+1$ | 52% |
| $[X,1000X]$ | $999X+1$ | 52.9% |

These assertions include each start allowed by the original problem. They permit an isolated failure at a given $M$. They give no new continuous endpoint for the conjecture. Compare [G32 alone](Count.md) and the previous scopes. The prime argument is a paper proof using published unconditional estimates. The formal verification is conditional on the stated analytic inputs.

## What the prime argument returns

A pair is **omitted through $N$** if every exact unit sum on the integers in $[2,N]$ omits both sites. By the [harmonic transfer](Count.md), it certifies every integer

```math
z\le M\le\min(N,2.718z).                        \tag{2}
```

If either omitted site equals the maximum then no such exact list exists. For any exact list that does exist, the pair lies inside its span and forces a gap.

Fix any integer $N$ at the stated scale. Fix $a=.965$ or $a=.98$ and six increasing real centres in $[0,10005]$, with consecutive spacings at least one. The [placement construction](Placement.md) and [six moment bounds](Signed.md) give **some** positive distance $d$ between these centres and an integer $z$ omitted together with $z+1$ through $N$, satisfying

```math
(d+.0001)z>aN,\qquad
              (d-.0001)(z+1)<(a+.0101)N.                          \tag{3}
```

No distance can be specified in advance. A fresh sample may be chosen for each placement.

## One contiguous block

Use $N=2X,\ a=.965$ and centres $0,1,2,3,4,5$. Whichever distance occurs, $1\le d\le5$, so

```math
z+1<2(.9751)X/.9999<1.96X,\qquad
             2.718z>2(.965)(2.718)X/5.0001>1.04X.
```

Take $l=\max(X,z)$ and $r=\min(2X,\lfloor2.718z\rfloor)$. If $z\le X$, then $r+1-l>.04X$. If $z>X$, the upper endpoint is $2X$, and $r+1-l>.04X$ again. Every integer of this run is certified by the same pair. Even if the endpoint itself is impossible, every exact list ending elsewhere in the run misses the pair in its span.

Here is a direct nonvacuity proof suggested by Tau. Every $42\cdot 2^u3^v$, $u,v$ nonnegative integers, is attainable. Start with $\{2,3,6\}$. Triple every entry and adjoin $\{2,7,42\}$, of reciprocal mass $2/3$. The only possible collision requires a previous 14, which never occurs. After the first step the maximum is 42. Each subsequent tripling multiplies the maximum by three. Finally double and adjoin 2 as often as required. These operations preserve exact reciprocal mass and distinctness. Sort the set.

Choose the largest $42\cdot2^b\le l$, so $b\ge988$ since $X\ge2^{1000}$. Its value exceeds $l/2$. At each step exchange 19 powers of 2 for 12 powers of 3. The multiplier is $531441/524288\in(1,1.014)$, and its 52nd power exceeds two. Since $52\cdot19=988$, some first value at least $l$ exists. It is below $1.014l\le l+.028X<r+1$. Thus the run contains an actual attainable integer. The assertion that **all** its members are attainable would be false in general. Prime maxima, for example, are impossible.

## Two potentially failing maxima

Let $N=U$, $a=.98$ and $s=U/m\in[100/53,1000]$. Call a distance useful for a maximum $M\le U$ when

```math
U\le dM\le2.65U.
```

Then $(d-.0001)M\ge.9999U>.9901U$, giving $z+1<M$ from (3). Also $(d+.0001)M\le2.6501U<2.718\cdot .98U$, so $M<2.718z$. Therefore any winning distance useful for $M$ certifies that maximum by (2).

* For $s\le2.65$, use the same six integer centres. Distances 1 and 2 are useful for $U$. Distances 3 through 5 are useful for $m$, since $s\le3$ and $5\le2.65s$.
* For $s>2.65$, use $0,1,2,s+2,s+3,s+4$. Distances inside either triple are 1 or 2. Distances across triples are in $[s,s+4]\subset[s,2.65s]$ because $4<1.65\cdot2.65$. The largest centre is at most 1004.

There must be a winning distance, so these maxima cannot both fail. Candidate lists at the two maxima could be entirely different. Each uses the omissions from a single placement at $U$.

If there are failures in $[X,Y]$, take the largest $U$. All failures then lie in $(.53U,U]$. Their number is at most $U-\lfloor .53U\rfloor<.47Y+1$, proving (1) after subtracting from $Y-X+1$. The same argument works for maxima lacking a certificate (2) if all allowed larger caps through $Y$ are permitted as sources. It does not give a simultaneous choice of pairs for all $Y$.

## The original denominators of the percentages

Use the [whole-doubling loss](Count.md) for late attainability, less than $10^{-6}$ of each complete $[V,2V)$ for $V\ge X$. For $Y=RX,\ 2,10,100,1000$ as the four respective values of $R$, ignore $Y$ for the numerator at a cost of at most one. Cover $[X,Y)$ to the ends of $j=1,4,7,10$ full doublings. The number surviving both tests is greater than

```math
\big(.53R-1-10^{-6}(2^j-1)\big)X-1 .
```

In order the four coefficients are $.059999,4.299985,51.999873,528.998977$. At $X\ge10000$ each bound exceeds the stated percentage times $(R-1)X+1$. The same complete first doubling, plus a possible endpoint, loses at most $10^{-6}X+1$ members of the common block. Late attainability need not be consecutive within it. These deductions use the explicit **first** G28 bound and retain its paper dependencies. No such dependency enters (1), (2), (3) or the elementary family.
