# Separated prime hits with a weighted signed sieve

**G23 paper proof for review.** Assume the analytic inputs and their adaptations in [distribution.md](distribution.md). Write

```math
k=11\cdot2^{6000},\qquad J=6004,\qquad B_{\rm w}=2^{\,2^{\,10000J k^2}} .
```

For **every** integer $B\ge B_{\rm w}$ at least two consecutive integers in $(B/e,B]$ have large prime divisors that exclude both of them from any exact sum of distinct reciprocals equal to one with maximum $B$. In fact the two exclusions hold even with the independent row choices in H4. Thus every exact representation in the original Erdős problem with such a maximum has a gap of at least three.

The threshold check gives $8340.1059<\log\log\log B_{\rm w}<8340.1060$. The [G22 argument](../../g22/adversarial/shared.md) gave 15272.18 on this scale, also with analytic steps to review. The previously open lower endpoint $1.116544\cdot2^{13475}$ has triple logarithm about 2.21. The proof here leaves a large interval between that endpoint and $B_{\rm w}$, and it does not give a percentage solved. The new starting point has **not** been proved in Lean. It is distinct from the G21 formal bound and the [G23 dichotomy about exact sums](../exact/README.md).

## Why the weighted version is different

An upper bound on prime pairs for the whole progression can be too expensive or inapplicable after we insist that a large family of other congruences hold. Those extra tests let us bias the sample toward integers with many prime hits. Their combined modulus here can be as large as $X^{.019}$. We keep it in the first square of the dispersion proof. This changes the cost of the three modulus lengths in different ways. We prove two sufficient [assignment rules](distribution.md#assigning-prime-factors-to-the-three-lengths) for subsets of the prime divisors required by the count, and select the level separately on millions of intervals. The weights in the unrestricted proof and its asymptotic error term cannot be used directly.

The [signed test](count.md) then pays one price when a marked factor pattern has positive weight and a different one when the weight is negative. The total on a composite input can itself be negative. There we interchange the two forms, count products of primes and apply an upper sieve to the other form. The independent numerical checks give the following conservative rates under the estimates of that proof.

| Quantity | Bound used |
|---|---:|
| Direct main term | 3.266298 |
| Mass for the correction, including endpoint effects | 0.0424 |
| Upper sieve price on this mass | 3.62 |
| Further error allowance | 0.003 |
| Resulting upper rate for two labels | 3.425 |

This last rate controls how much the primes can concentrate within each group. The proof needs no hypothesis that primes in different groups are independent.

## Sample and moments

Use [the eleven-group geometry](../../g22/triple/README.md#geometry) with these values of $J,k,B_{\rm w}$. The sizes of the eleven groups are equal. The integer construction, including its choice of medium prime classes, uses only $k>2^{180}$ and the scale comparisons there. In its notation $D<k^{1000k^3}$, $C_*=\max c_i<k^{1000k^2}$, $X=SB/D$, and $V=\log X>2^{9000J k^2}$. In particular $C_*^2 C_*!<B$ and $V>10^{100}$. Use $Z=2^{k^{3/2}}$, $W=\prod_{p\le Z}p$ and $w=\varphi(W)/W$. Fix the class $n_0\bmod W$ avoiding all the affine roots. Let $n$ run in this class in $2.997X<n\le2.999X$. Put $N=.002X/W$.

Keep the [polynomial $P$](../../g22/local/count.md#a-finite-polynomial) and the [additional polynomial $Q$](../../g22/adversarial/shared.md#a-second-polynomial), with

```math
h=.00943\,V/(k\log k),\quad Y=10^{-13}V,\qquad
 \delta=.0095,\quad \lambda=.48 .
```

In particular $P$ has one short coordinate per label, each integer weighted by $y(m)=1_{\log m\le Y}/(1+\log(m)/h)$. The product of the integers in a row is squarefree, avoids $W$ and is at most $X^\delta$. Each prime assigned to coordinate $i$ contributes $1/p-1_{p\mid T_i(n)}$ with $T_i(n)=A_i n+b_i$.
 Write $I=\sum y^2(m)/m,\ J_1=\sum y(m)/m$ on all integers prime to $W$. In $Q$ sum over the choices of one coordinate to replace by an unweighted integer in $(e^Y,X^\lambda]$ outside the $X^\delta$ limit. Retain the squarefree and coprimality tests and multiply the whole sum by $J_1/(wV)$.

Use $M_d=I^{k-d}J_1^{2d},\ T=kJ_1^2/(wVI)$ and write $[f]=\sum_n f(n)/(NM_0)$. Let $C_g$ count primes among the labels of group $g$, $C=\sum_g C_g$, and $\epsilon=10^{-5}$. We use

```math
\begin{split}
 [P^2]&\le1+\epsilon,\quad [P^2 C]\ge(1-\epsilon)T,\quad
 [P^2\textstyle\sum_g C_g^2]\le(1+\epsilon)T+3.425T^2/11,\\
 [P Q]&\le\epsilon T,\quad [Q^2]\le(\lambda+\epsilon)T+\epsilon T^2,\quad
 [P Q C]\ge(\lambda-\epsilon)T-\epsilon T^2 .
\end{split}                                                    \tag{1}
```

Here are the adjustments to [the moment proof](../../g22/adversarial/shared.md), with exact numerical checks.

* $4160<\log k<4162$, $k^4/(wh)<10^{-20}$, $h/Y<10^{-20}$, $\log k-17<\log(1+Y/h)<\log k$. The [harmonic estimates](../../g22/local/count.md#size-and-concentration) give $|I/(wh)-1|<10^{-10}$ and $wh(\log k-18)<J_1<wh(\log k+1)$. Therefore $T>.00943(4160-18)^2/(1.0000000001\cdot4162)>38.7$.
* The sum of mean logarithms for ordinary coordinates is below $.009433V$, and the sum of variances is below $1.01khY$. Even after allowing $4Y$ for marked factors this leaves more than $.000066V$ of room. The tail probability is below $10^{-10}$. The repetition probability stays below $10^{-12}$, the matrix error below $10^{-9}$ of the enlarged comparison. The [reference pairings and mixed estimates](../../g22/adversarial/shared.md#model-calculation) thus have the same $10^{-8}$ accuracy for nonzero diagonal reference estimates and the same error bounds on zero reference terms.
* The mass rounding for every polynomial product still has total error below $X^{.98}$ since $2\lambda+2\delta=.979$. For the one-prime $P^2$ calculation use $X^{.99}$ as in the shared argument since $31/32+2\delta=.98775$. For $P Q$ with a prime the complete modulus now reaches at most $x^{.4991}$, since $\lambda+2\delta=.499$ and $F=A_i W$ has $\log F\le2^{k^{1.6}}$. Use the mean estimate on [Peng, pp. 11–12](https://hexagonmath.org/pdf/2612.00039v1#page=11) with $d=.0005$.
 The divisor powers, number of labels and coefficients fit (D1)–(D2) of [the distribution proof](distribution.md#from-a-packing-to-a-distribution-bound). Replacing $\Lambda(T_i)/V$ by a prime indicator works with the same higher-power bound and the same estimate $|\log T_i/V-1|<k^{-3}$, including for the signed mixed product by Cauchy.
* By [the two-label proof](count.md) the weighted prime pair rate for each distinct $i,j$ is at most $3.425(T/k)^2$. There are fewer than $k^2/11$ ordered distinct pairs within groups. The one-prime upper estimate handles the diagonal.

If no two occupied groups have difference between 3 and 8 then at most three groups are occupied at each sample. Use $C^2\le3\sum_g C_g^2$ and $[(PC-TP-Q)^2]\ge0$. By (1) this contradicts

```math
1-8\epsilon-3\cdot3.425/11-(3-.48+6\epsilon)/38.7>.0007 .
```

A direct implication without division by $P$ is checked in separated. Thus two primes occur at the separated positions. For their distance $d=h_j-h_i$, the integers

```math
(c_i/d)T_i(n),\qquad (c_j/d)T_j(n)
```

are consecutive in $(B/e,B]$. Their primes exceed $B/C_*$ and $C_* C_*!$, and have square above $B$. For either prime $p$ the required row identity after clearing would make the sum of $C_*!/m$ on a nonempty set of multipliers $m\le C_*$ divisible by $p$. This positive integer is smaller than $p$, an impossibility. A representation starting above the smaller site has total less than one by harmonic comparison. Hence both sites lie in its span and both must be missing. See the earlier two-site implication.
