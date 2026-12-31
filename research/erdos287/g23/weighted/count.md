# The weighted count on a pair of labels

> In the G41 argument, use [the direct sieve estimate](../../g39/Sieve.md) for the expectation bounds and [the marked corrections](../../g39/marks/Review.md). The historical constants in this note apply to their own parameters.

Use the [sample, normalizations and result](README.md) for the eleven groups. The goal for distinct labels $i,j$ is

```math
\sum_n P(n)^2 1_{T_i(n),T_j(n)\ {\rm prime}}\le3.425\,\mathcal M,\qquad
 \mathcal M=\frac{NM_2}{w^2V^2}=NM_0(T/k)^2 .
```

We use the [distribution estimates](distribution.md) for primes and products. This is a paper proof for review.

## The test

Set $E=\{i,j\}$, $z=4/68$. In $P_E$ set all divisibility indicators on these two labels to zero. For $y=T_j(n)$ use the indicator $R$ that $y$ has no prime factor below $X^z$. All endpoints for the individual factor exponents are half open, with the lower endpoint included. Use the [coefficients](w1900.json), the empty coefficient one, other entries in millionths. Write $A$ for their sum over all **subsets of distinct prime divisors** of $y$ in the marked bins. A subtuple contributes its coefficient even if other divisors occupy those bins. On an input with $R=1$ and no repeated prime this is the binomial multiplicity formula

```math
A_\lambda=\sum_m c_m\prod_l {m_l(\lambda)\choose m_l(m)},
```

where $\lambda$ is the full list of bins of the prime factors of $y$, $m$ a marked list, $m_l$ the number in bin $l$. The bin of index $l$ has endpoints $l/68,(l+1)/68$. Put $E_\lambda=(-A_\lambda)_+$.

At two primes $P_E=P$, $A=R=1$ and $\Lambda(T_i)\ge V$. We use the sum

```math
P_E^2\frac{\Lambda(T_i)}V R A,\qquad
       P_E^2\frac{\Lambda(T_i)}V R E_\lambda .
```

For the second expression we need only inputs with no repeated prime in $y$. On these inputs the sum is nonnegative. On the others, allowing the first term in full costs at most $X^{.98}$ in total error. Indeed when $R=1$ we have $p^2\mid y$ for some prime $p\ge X^z$ in this case. The number of such integers through $10DX$ is below $20DX^{1-z}$. There are at most 17 factors, since all values of $T_i,T_j$ are between $X$ and $X^{1+10^{-10}}$. We have $|A|\le3\cdot2^{17}$, $\Lambda(T_i)<2V$ and $|P_E|^2\le X^{.019}(1+V)^{4k}$ by [the expansion](../../g22/local/count.md#counting-the-mass-and-single-primes). The same estimates give error below $X^{.9}$ from higher prime powers at $T_i$ in the second term. In what remains of that term, replace $\Lambda(T_i)/V$ by $1+10^{-9}$ times an upper sieve for $T_i$.

## The direct side

Keep [the two sieve ranges](../../g22/adversarial/switch.md#direct-and-reversed-sieves). The short range $Z<p<X^{10^{-12}}$ has level $X^{.000004}$. The local probabilities after testing $T_i$ are $g_p=1/(p-1)$ for hits on $T_j$. All marked primes are above the short range. Sum the labeled assignments of a marked list to distinct primes in their bins, divided by $\prod_l m_l!$. The first three positions starting with the largest bin are subdivided into 20 equal intervals each, retaining the labels for ties. This gives every ordering its proper weight. Write $b$ for the level exponent on this subcell from [the placement argument](distribution.md#assigning-prime-factors-to-the-three-lengths), $t$ for the **sum** of the marked exponents and $s=(b-t)/z$. On an accepted cell $s\ge1$.

The long Rosser weight has level $X^{b-t}$. If $c_m>0$, take $U_s U_l$ with long endpoint exponent $\min(z,(b-t)/2)$. Subscripts on $U,L$ denote short or long range. Shrinking the range in this upper bound can only increase the exact no-hit indicator. If $c_m<0$, take zero when the subcell has zero level or $s<2$. Otherwise use the lower expression

```math
U_s L_l-(U_s-L_s)U_l
```

with long endpoint $X^z$. This is at most the no-hit indicator by [the signed sieve inequality](../../g22/adversarial/switch.md#direct-and-reversed-sieves). At either sign all products satisfy the two-slot support used in (1) of the distribution proof. The fixed class modulo $W$ already avoids all prime factors through $Z$.

Use [the explicit expectation calculation](../../g22/adversarial/switch.md#estimating-the-expectations) with [Bordignon, Johnston and Starichkova, Prop. 13](https://arxiv.org/pdf/2207.09452v6#page=14) and [Table 1](https://arxiv.org/pdf/2207.09452v6#page=5). In particular the dimension excess is at most $10^{-10}$. For $g$ on the long range and $g'_p=1/(p-k+1)$ on the short range the upper and lower bounds divided by the respective no-hit products are $F(s')+1.1\cdot10^{-8}$ and $f(s')-1.1\cdot10^{-8}$ at the actual sieve parameters $s'\ge2$. On combining the two ranges, the no-hit product at endpoint $X^a,\ z/2\le a\le .25$, is $e^{-\gamma}/(w a V)$ with relative error below $10^{-9}$. This follows by the same Mertens bound, since $Z$ is smaller but still larger than $2^{k}$.

The short factor and $P_E^2$ are dependent. With $\mathcal E$ the independent model expectation of $P_E^2$ when both labels are avoided and $\Pi_s$ the short no-hit product with probabilities $g$, we have

```math
\mathbf E[P_E^2\,1_{\text{no short hits}}]=\mathcal E\Pi_s,
 \qquad \mathbf E[P_E^2(U_s-L_s)]\le1.1\cdot10^{-6}\mathcal E\Pi_s .
```

Indeed conditioning on short hits gives the [change of probabilities](../../g22/local/count.md#two-labels-without-discarding-the-overlaps) to $g'$ with the exact normalization cancellation. The short parameter is $4\cdot10^6$, giving the indicated error by the difference $F-f$ and the two explicit errors above. Also $|\mathcal E/M_2-1|<10^{-8}$.

Consequently, after division by $\mathcal M$ and omission of the product $\prod g_p$ on the marks, the rates in the two directions can be taken to be

```math
e^{-\gamma}F(s)/z + .00015,\qquad
   e^{-\gamma} f(s)/z - .00015.
```

The zero-level lower rate is simply zero. For $1\le s<2$, $f(s)=0$, and using the reduced endpoint with parameter two gives $e^{-\gamma}F(2)\,2/(b-t)=2/(b-t)$ as required. For the stated error use $F(s')\le2$ at $s'\ge2$. In a lower term the short upper factor divided by the exact conditional no-hit expectation is between 1 and $1+1.1\cdot10^{-6}$, so its multiplication into $f(s')-1.1\cdot10^{-8}$ costs at most the error times that upper ratio, even if the latter difference is negative. The subtracted short gap costs at most $1.1\cdot10^{-6}(2+1.1\cdot10^{-8})$. Including the two relative errors in the preceding paragraphs, the error before division by $a$ is below $3\cdot10^{-6}$ in either direction. Use $1/a\le34$.

Replace each $g_p$ measure in exponent coordinates by $d\alpha/\alpha$. The discrepancy on a subinterval of a marked bin is less than $10^{-60}$ by [Rosser and Schoenfeld, Theorem 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) and summing $2/p^2$, since $\log X>10^{100}$. Equivalently use the logarithm of the reciprocal no-hit product. The integrated test is monotone in each coordinate on a subcell, with absolute value and total variation in that coordinate at most 40 by [the sieve bounds](../packing/prices.md). For a constant value zero on a discarded cell this is immediate.
 There are fewer than $10^7$ subcells and at most five integrations in each, of reciprocal mass less than one per slot. Dropping diagonals costs below $10^{-40}$ in total by summing $4/p^2$ on them. These replacements together cost less than $10^{-8}$.

The integral with the signs of the coefficients and no errors is the $\mu$ in [the independent integration](../weightedmu/README.md). The primary price table, calculated as in [the earlier fixed-shift proof](../packing/prices.md) with the new levels, yields $\mu<3.266298$. Its signed terms use the upper integral for a positive coefficient and the lower integral for a negative coefficient. The total absolute coefficient mass including the logarithmic volumes and factorials is less than 3. Thus the direct rate is at most

```math
\mu+.00046
```

before transfer errors. Here and below all rates are in units of $\mathcal M$.

## The correction

Every contributing profile of $y=T_j(n)$ has total exponent $t_*$ in $[1,1+10^{-10}]$. By the [exact enumeration](../weightednu/README.md), all negative profiles in this range have at least four factors, with the smallest in a bin of upper endpoint at most $16/68$. There are at most 50271 relevant profiles even including both boundaries. An assigned product with repeated primes may be added to this **nonnegative** expression. Take all ordered assignments of primes to their specified bins, divided by the factorials of the bin multiplicities. This counts every squarefree product exactly once. Designate one occurrence in the smallest bin, leaving the other variables unrestricted in their respective bins apart from the product interval. The coefficient of each remaining product after factorial division is at most one, since its prime factorization fixes the unordered labels. Thus each profile fits the product estimate of [the distribution proof](distribution.md). The distinguished prime has exponent between .055 and .24 relative to $x=x_+$.

Take $x_\pm=A_j c_\pm X+b_j$, with $c_-=2.997,c_+=2.999$. In the **unrestricted count** of these products through $(x_-,x_+]$, replace each prime measure by $du/\log u$, successively. At fixed other factors of product $H$, every nonempty interval has upper endpoint at most $x_+/H$, and its lower endpoint is at least $X^z$. The cost per variable is at most

```math
10^{12}(1+V)^2 X^{-z/32}x_+/H
```

by [Peng (6)](https://hexagonmath.org/pdf/2612.00039v1#page=9), removal of higher powers and partial summation. Each remaining reciprocal mass is bounded by $2V$. Even using 17 variables, $E_\lambda<4000$, the stated profile count and $x_+/(x_+-x_-)<5000$, the summed error is less than $10^{-10}(x_+-x_-)/V$.

Writing $y=\prod p_i,\ \alpha_i=\log p_i/V$ gives continuous density $\nu(t_*)/V$ per unit $dy$. Indeed $dp_i/\log p_i=p_i\,d\alpha_i/\alpha_i$ and $dy=Vy\,dt_*$ at fixed first $r-1$ coordinates. Here $\nu(t_*)$ sums the slice integrals at total $t_*$, weighted by $E_\lambda$ and divided by the factorials. The [independent calculation](../weightednu/checked.txt) proves $\nu(t_*)<.042397348$ throughout. Thus the unrestricted total with these weights is at most $.0424(x_+-x_-)/V$.

Upper-sieve $T_i$ with the same short upper factor and long upper Rosser weight at level $X^{.553}$, endpoint $X^{1/4}$. The long parameter is $4\cdot.553\in(2,3)$, so the independent price per unit of product rate is at most $2/.553+.00015$, by the same bounds as before. Multiplication by $1+10^{-9}$ still gives less than 3.62. Consequently the correction rate is at most $3.62\cdot .0424$.

## Transfer at the fixed and variable moduli

Expand $P_E^2$ into tests on roots other than the two labeled ones, of squarefree modulus $q\le X^{.019}$. The absolute coefficient for specified hits at $q$ is bounded by $\tau(q)^2(1+V)^{2k}$ as in [the earlier transfer](../../g22/adversarial/switch.md#transfer-to-the-actual-classes). An intersection with a main sieve divisor forces two different roots and vanishes in both models. The fixed class for label $l=i$ or $j$ has modulus $F=A_l W$ with $\varphi(F)=A_l\varphi(W)$, reduced residue $A_l n_0+b_l$, and all its prime factors below $x^{.055}$. In that coordinate the other roots are the reduced forms of $(h_l-h_r)/c_l$. Thus all moving classes are units and distinct away from $F$, their rational heights are at most $F$, and all primes dividing the numerators, denominators or pair determinants divide $F$ by [the construction](../../g22/local/geometry.md#translation-and-division).

For the direct term use [the prime distribution bound](distribution.md) at both endpoints and divide by $V$. For each switched profile use the product version on its whole interval. The main density in the direct term is
$(x_+-x_-)/(V\varphi(F))=N/(wV)$ with the endpoints for that label, and in the switched term use the actual unrestricted product count divided by $\varphi(F)$. The probability of a joint moving test at coprime $q,t$ is $1/\varphi(qt)$ in either case. This gives the independent model used above, including the scale $\mathcal M$. With at most $2V$ dyadic auxiliary lengths and the bounds above on profiles and subcells, the total distribution error is bounded by

```math
10^{30} V D X(100V)^{4\cdot10^{18}}(1+V)^{2k}e^{-V^{1/100}/4}
                        <10^{-9}\mathcal M .
```

For the comparison use $M_2>1$, $1/w\ge1$, $N=.002 X/W$ and [the scale bounds](distribution.md#from-a-packing-to-a-distribution-bound). This also absorbs the earlier $X^{.98}$ and $X^{.9}$ terms with room. The total rate is therefore less than

```math
3.266298+3.62\cdot .0424+.003 < 3.425 .
```

The concluding scalar implication is rate. All transfers and analytic estimates above are paper arguments.
