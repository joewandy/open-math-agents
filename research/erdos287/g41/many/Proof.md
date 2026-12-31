# How many pairs the same list must miss

This is a consequence of the [G41 estimates](../Theorem.md). It uses the concentration argument of [G39](../../g39/count/Proof.md) at the new scale. No moment of degree four involving the long polynomial and no further distribution result is needed.

Fix any integer $M\ge M_0$, with $k,J,M_0$ as in G41. Write $L=\log M,\ \gamma=2.997/8.0001$. There are two positive coprime integers $a,b<L^{1/8}$ and **one common set** $Y$ of more than

```math
M/L^{250 k}>M^{.999}
```

pairwise disjoint pairs indexed by left endpoints $z$ with

```math
\gamma M<z=ap_z<z+1=bq_z\le M .
```

All $2|Y|$ primes are distinct and exceed $M^{.99}$. The choices may depend on $M$.

For any list $A\subseteq[2,M]$ ending at $M$, let $g(A)$ count adjacent pairs missed inside its span. Let $d$ be the reduced denominator of its reciprocal sum, and let $\omega_{>B}(d)$ count the distinct prime divisors of $d$ larger than $B$. Then

```math
\boxed{\quad g(A)+\omega_{>M^{.99}}(d)\ \ge\ |Y| \quad}                  \tag{16}
```

whenever its first term is at most $\gamma M$. In particular this holds for **every list** with reciprocal sum at least .99, including every exact unit sum. An exact list misses every pair in $Y$, not merely the stated number somewhere in its span. For a list of mass at least .99 with steps at most two, (16) forces $\log d>.99\,M^{.999}\log M$. Thus the conclusion concerns rational targets as well as one. There is no inference from small real error alone to a small reduced denominator. A single long jump can account for many missed pairs.

## Argument count

In the proof of G41, let $A_0$ be the number of classes of the underlying argument $n\bmod W$ avoiding all $k$ roots. Use the same reserve, forms, positions and weights in every class. The six inequalities hold in each class with the same right sides. Indeed the class at label $i$ changes only its reduced residue at $F$. The complete character bound is a maximum over these residues. In a short convolution the class enters the character expansion with total absolute coefficient one. The unit-ratio modification at an intersection changes character factors only by phases. In the smooth term the correction for the class is constant on the frozen quotient. The off-diagonal projection has removed the long class before forming the second square. The partner and other roots in all moving moduli have not changed. These are individual inequalities on disjoint classes. Their errors are normalized before averaging.

As in [G39, section 1](../../g39/count/Proof.md#1-uniformity-and-the-choice-of-class), at most $k$ residue classes are lost at any wheel prime not dividing $D$, and each such prime exceeds $2k$. The zeta bound there gives

```math
A_0/W\ge\exp(-2k\sum_{p\le Z}1/p)\ge(1+\log Z)^{-6k}\ge k^{-12k}.
```

Thus with $N_*=A_0(.002X/W)$ one has $N_*>M/L^k$. Indeed $X=SM/D$ and $\log D+13k\log k<(1000k^3+13k)\log k<k\log L$. Use $[\,\cdot\,]$ here for the sum over this union divided by $N_* I^k$. The same six estimates now hold for these brackets. Write $H=\sum_g C_g^2$ and $F_n=C^2-3H$ at $n$. The square used in the G41 proof gives

```math
[P^2 F]\ge 2T[P^2C]+2[PQC]-T^2[P^2]-2T[PQ]-[Q^2]-3[P^2H]
       > .001\,T^2>1 .
```

All terms involving $Q$ are now gone. If $F_n>0$, the occupied group indices contain a pair at distance 3 through 8 by the same combinatorial argument.

Let $w_n=P(n)^2/(N_* I^k)$. Expand the fourth power in absolute values term by term **before** discarding the product caps. Its combined periods are at most $X^{4(.0125)}=X^{.05}<.002X/W$ and coprime to $W$. The count in a residue of each period on a fixed class is at most twice its continuous share. Enlarge the sum of uniform averages by dropping the product caps and taking all local choices with coordinate weights bounded by one. At any prime $p\le X$ outside $W'$ at most one root hits. Thus

```math
Y_p=\sum_i|1/p-1_{p\mid T_i}|\le 2,\qquad
 \mathbb E Y_p\le2k/p,\qquad (1+Y_p)^4\le1+40Y_p .
```

The four choices, each of which may be empty, give precisely the last power locally. The Chinese remainder theorem and $\sum_{p\le X}1/p\le e\log(1+V)$ give

```math
\sum_n P(n)^4\le 2N_*\prod_{Z<p\le X}(1+80k/p)\le2N_*(1+V)^{240k},
 \qquad \sum_n w_n^2\le L^{243k}/M ,
```

since $I>1,\ V\le L,\ 2^{240k+1}\le L^{2k}$. By Cauchy and $F_n\le k^2$, more than $M/(k^4 L^{243k})$ arguments have positive score. Choose two separated hits at each. Among at most $k^2$ label pairs there is one fixed pair appearing on more than $M/(k^6L^{243k})$ arguments.

## Sites and denominators

Fix those labels. As in the [common-pair proof](../Theorem.md#location-and-the-actual-list), division by their shift difference $\Delta$ gives the consecutive integers with $a=c_i/\Delta,\ b=c_j/\Delta$. They are coprime multipliers because any common factor divides 1. Different arguments give disjoint pairs since $D>2\Delta$. Both primes exceed $M/L^{1/8}>M^{.99}$ and cannot coincide within a pair. On either label the prime values increase strictly, so selecting one pair and removing every other pair using one of its primes consumes at most three pairs. This yields the stated $Y$, since $3k^6<L^{7k}$, $\log L<\sqrt L$ and $\sqrt L>250000k$.

For any selected site of $Y$, let $p$ be its corresponding prime. Put $m=\lfloor M/p\rfloor<L^{1/8}$. Multiplication of the rational sum by $p\,m!$ and reduction at $p$ yields the nonempty sum of $m!/j$ over its selected multiples $jp$, between 1 and $m!m<p$. If $p\nmid d$ the reduction would be zero. Thus every touched pair costs at least one of the distinct primes counted in (16). Each untouched pair inside the span contributes one to $g(A)$.

Finally if $A$ starts above $\gamma M$, with $a_0=\min A$, its sum is at most

```math
\log(M/(a_0-1))\le\log(1/(\gamma-1/M))<.99 .
```

For $M\ge10^4$, $1/(\gamma-1/M)<2.68$ and the terms of the exponential series through degree four already give $e^{.99}>2.68$. This proves the stated mass criterion. At the assigned $a=8200$ it applies to all exact lists irrespective of the particular start, including the actual late examples. The $a=434$ assignment remains below the threshold for this argument.
