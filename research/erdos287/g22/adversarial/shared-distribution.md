# Sharing the auxiliary modulus between the two columns

This is the analytic step of [the extra-coordinate argument](shared.md). Use [Peng v1, §§5 and A–B](https://hexagonmath.org/pdf/2612.00039v1#page=10), the [fixed-class and size changes](../local/distribution.md), [the three-factor argument](../triple/distribution.md), and the [product variant](switch-distribution.md). The main difference here is which variables are on the outside of the **first** Cauchy inequality. We retain the auxiliary modulus $q$ and its label $u$ there. This costs room in the short modulus and imposes an extra equality of classes in the main term. It avoids a second copy of the auxiliary modulus in the complete sum.

## Claim and support

Use [estimate (D)](../local/distribution.md#estimate-used) for both primes and [a product with one prime variable](switch-distribution.md#a-product-with-one-prime-variable), with the following changes. Write $v=\log x$, $X\le x\le 10DX$ for the endpoints in [the construction](shared.md). Take

```math
k=11\cdot 2^{11000},\qquad J=11004,\qquad
 b=.568,\quad 0\le\theta\le .01320,\quad q\in[Q,2Q),\quad Q=x^\theta ,
 \quad q\le x^{.01320}.
```

All conditions on $F$, $v$, the classes, roots and auxiliary weights in (D) remain. In the product variant keep its roughness conditions and allow the distinguished prime in any interval in $[x^{.14},x^{.24}]$. In particular $F$ then has no prime $\ge x^{.14}$. Use the same total error $x\exp(-v^{1/100}/4)$ for either estimate. We need these estimates only for the following main weights, separately, with normalization $\mathcal A=(100\log X)^{4\cdot10^{18}}$, independent of the auxiliary coefficients.

* The short factor is either Rosser weight on $Z<p<X^{10^{-12}}$ at level $X^{.000004}$. Its coefficients on squarefree numbers up to this level have absolute value at most one.
* The long factor is an upper Rosser weight at level $X^{.56799}$ on $X^{10^{-12}}\le p<X^\eta$ for $\eta=.152$ or $.25$.
* Alternatively include a prime mark $p$ from $[X^{.152},X^{.233})$ in the long factor. Sum the following weights multiplied by that mark, over all such primes. One choice is the lower Rosser weight with endpoint $X^{.152}$ and level $X^{.56799}/p$. The other is the upper Rosser weight with endpoint $X^{.05}$ and level $X^{.56799-.05}/p$. Both start at $X^{10^{-12}}$. Here multiplying by the mark means including $p$ as a divisor of the tested number, with coefficient one.

Use [the prefix conventions](switch.md#direct-and-reversed-sieves). Divide into ordered dyadic prime boxes meeting the support. Include the mark as first slot when present. Write $l_j$ for the logs to base $x$ of the upper endpoints. After the dyadic enlargement every prefix satisfies

```math
\sum_{i<j} l_i+2l_j\le .567991,\qquad
  \sum_{i<j} l_i+3l_j\le .567991\quad (j\text{ odd},\ j\ge3).     \tag{1}
```

The cubic inequality holds also at $j=1$ for unmarked tuples. To see this, for an upper unmarked or a lower marked tuple, the odd slots from three on are exactly the tested slots. For the marked upper **error** term slot $j-1$ is tested instead. The extra exponent needed for the cubic inequality at $j$ is at most .05, already reserved in that level. For the square bounds at the mark and the following slot use $2\cdot.233<.56799,\ .233+2\cdot.152<.56799$. Otherwise a test or the preceding test suffices. Each tuple has fewer than $10^{18}$ slots. The cost in log scale of replacing primes by upper endpoints is below $10^{-6}$.

## Splitting into three factors

The estimates (D1) and (D2) in [the two-factor proof](../local/distribution.md#2-accounting-for-the-starting-scale) hold here, also with $b_0=x^{10^{-26}}$ on the right in (D2). Indeed $\log k>7625$, so $10^6 b'(k+3)H_{\rm ord}<k^{1.1}$ and $10^6(k+3)H_{\rm ord}k^{-1.2}<10^{-100}$, where $H_{\rm ord}=100(10^{18}+20+J)$ and $b'$ is as there. The other terms are bounded by [the same comparison](../triple/distribution.md#size-of-the-discarded-factors). Keep $\tau_*=5\cdot10^{-11}$.

For a main dyadic modulus length $x^\xi$ with $\xi+\theta<.5-\tau_*$, use the mean estimates over complete moduli in [the two-factor proof](../local/distribution.md#3-dependence-on-the-classes-and-conclusion) and [the product proof](switch-distribution.md#small-complete-moduli). For the latter, the short prime still has exponent at least .14 and the long variable lies between $x^{.75}$ and $x^{.86}$ up to a fixed length factor. Thus the short prime character estimate, the bound with $x^{.93}$ in the large sieve, and the fixed-class PNT calculation apply, using .14 in place of .143 there. For both statements, the preparations up to retained boxes are unchanged. The primes use [Peng p. 12](https://hexagonmath.org/pdf/2612.00039v1#page=12), and the products need only the analogous two-variable partition. The pointwise bounds for the unsplit main coefficient follow from the two-bin argument below.

For $.5-\theta-\tau_*\le\xi\le b$, either one Heath–Brown length has normalized exponent at least .43, or a subproduct has exponent $\nu\in[.10,1/3]$. Indeed if no such subproduct exists the terms below .10 sum to less than .10 and at most two terms can exceed $1/3$. Shared.lean proves the alternative. In the product statement we already have the second case, allowing endpoint displacements.

**Type I.** Use the two capacities .208 and .36. Reserve .000004 for the short divisor in the latter, leaving .567996, enough by the squared inequality in (1). Keep the fixed estimate of [the earlier three-factor calculation](../triple/distribution.md#two-types-of-box). The diagonal is below $-.015$, Poisson zero below $-.11$, ordinary and exceptional fourth-power bounds at most $-.172$ and $-.017$, respectively. The other length inequalities are the same as there, proved at these parameters in Shared.lean. This part continues to use the ordinary, unshared auxiliary weight.

**Type II.** Put $N=x^\nu,\ M=x/N,\ w=\nu-\theta$, with $N,M$ the short and long box lengths here. Let $s_0,a,b_1$ denote the three factors of the main modulus, $r=ab_1$, of ideal lengths

```math
S_0=x^s,\quad A=x^d,\quad E=x^f,\quad R=AE=x^\rho,\qquad \xi=s+\rho .
```

The shared modulus will have length $S=Q S_0$. Put $\beta=w+\rho$. We arrange

```math
s\le w-\tau_*,\qquad 2\beta-d\le .94702,\qquad
                   2\beta+3d\le 1.89402.                       \tag{2}
```

Take $D_0=.5682,\ \gamma=.5661/D_0$, working in logarithms. If $w\le5D_0/9$, then $.08\le\gamma w\le .3145$. Scale (1) by $\gamma$ and use [the real packing rule](../triple/packing.md) and Packing.lean at $\gamma w$, padding with zeros as needed. The only potential exception is a mark with $3\gamma l_1>.5661$. Put this entire slot into the middle bin. Its scaled size is less than .234 and exceeds .1887. The remaining two bins have enough capacity for the rest, since the shared capacity for the last two after taking the mark is at most the capacity of the third bin alone. The two-bin rule applies by the squared inequalities after slot one. Shared.lean proves this placement.

Undoing the scaling, put the short divisor in the last bin. We get

```math
s\le w-10^{-6},\qquad d\le 4D_0/9,\quad
 f\le 2D_0/3-w+.000006,\quad d+f\le D_0-w+.000006 .
```

For $5D_0/9\le w\le1/3$, use the two-bin capacities $w-.000001$ and $.568-w+.000001$ with the last bin empty, again reserving the short divisor first. Both sets of bounds imply (2). This calculation uses the short length reduced by the auxiliary modulus in **all** placements.

Now use [the Fourier expansion and coloring](../triple/distribution.md#keeping-the-factors-disjoint). Include every mark before the expansion, with a prime slot restricted to its stated interval. Each prefix test is an interval of a log product, including for the reduced upper error level. The Fourier costs and normalization are thus unchanged. After expanding, separate the interval test on $s_0ab_1$, and use $R\le r<4R$ before stripping. Use distinct colors for $s_0,a,b_1,q$. Keep the same coloring in both squares and bound uniformly before averaging. The absolute costs are the same as before.

## The first square and the common class

Fix a short class $v_F\bmod F$, rescale the original long variable $m'$ to $m=B'm'$ with $B'$ the main denominator, and include its divisibility and $m'=c\overline{v_F}\bmod F$ in the coefficient as in [the earlier class change](../local/distribution.md#3-dependence-on-the-classes-and-conclusion). Write $\mathfrak a\ne0$ for the rescaled main root, $u'$ for the rescaled auxiliary class at $q$. The coefficient of $r$ is the convolution of those of $a,b_1$, bounded by a divisor power. For a fixed Fourier separation, the discrepancy is of the form

```math
\sum_{m,s_0,q,u} \widetilde\alpha_m\,g(s_0)\gamma(q,u)
 \sum_{r,n}\lambda'(r)\beta_n
 \left(1_{\substack{mn=\mathfrak a\ (s_0r)\\mn=u'\ (q)}}
       -\frac{1_{(mn,s_0qr)=1}}{\varphi(s_0qr)}\right).
```

Here $\beta_n$ is the short box coefficient restricted to $v_F$. The symbol $\gamma(q,u)$ now denotes the auxiliary weight. The main and auxiliary classes are units for the relevant moduli.

Apply Cauchy on $m,s_0,q,u$, retaining the support of $s_0,q,u$ and enlarging the long sum by the smooth majorant of [Peng p. 15](https://hexagonmath.org/pdf/2612.00039v1#page=15). The norm prefactor is at most $MS\exp(v^{1/1000})$, since the count of labels at $q$, and the colors and coefficients, are absorbed by ordinary divisor moments in (D1). The scale of the resulting sum of squares is

```math
R_* = M N^2/S .
```

Write $s'=s_0 q$ for the actual shared modulus, and $r_1,r_2$ for the two remaining moduli. On $s'$ the two columns have exactly the same unit class $\mathfrak a\bmod s_0,\ u'\bmod q$. In particular **their short variables must agree modulo all of $s'$**, including $q$. In the following estimates the same support condition for $s_0,q,u$ is used in every term of the opened square.

Here are details of the changes to [Peng Lemmas 5.5–5.7](https://hexagonmath.org/pdf/2612.00039v1#page=15).

1. For fixed $m,s_0,q,u$, both $n_i$ lie in one class modulo $s'$ on the actual base region, since the long variable is a unit there. For the remaining main divisors we need only the progression $(mn_i-\mathfrak a)/s_0$, of step $mq$. There is no variable auxiliary divisor to enumerate in either column. The available lengths divided by step are $\gg N/S$, with a power margin by (2). The label multiplicity and number of decompositions of $s'$ are at most powers $\tau(s')^{J+2}$. Apply Lemma 5.5 to the progressions and then ordinary moments to $m,s_0,q$ as in (D1). This gives the base moment $R_*\exp(v^{1/1000})$ with the required squared multiplicities. A single actual column gives the corresponding bound for the mixed term. The cost of summing over $s_0,q$ has length $S_0Q=S$, already included.
2. In the comparison square and mixed term take $A'_i=s'r_i,\ U_i=r_i$ in the proof of Lemma 5.7. The comparison density on short units is

```math
\frac{\varphi([A'_1,A'_2])}
 {[A'_1,A'_2]\varphi(A'_1)\varphi(A'_2)}
       =\frac1{[A'_1,A'_2]\varphi(s'\Delta)},\qquad
 \Delta=(r_1,r_2).
```

The mixed Möbius divisors come only from $r_2$, since the long variable is already coprime to $s'$. Their tail gains the same reciprocal divisor factor as on p. 16. On the retained range $u_0\le e^{v^{1/16}}$ the mixed modulus $u_0 s' r_1<x^{.59}$ by $\xi+\theta\le .5812$. The long length is above $x^{.66}$. Thus the 100 integrations by parts in the mixed term still give a power saving with room for the moduli. The comparison rounding uses the same absolute bounds, summing the extra weights in $s'$ by (D1).
3. The actual diagonal $n_1=n_2$ costs a relative $S/N$ before divisor weights. For $\Delta>e^{v^{1/16}}$, compatibility gives $s'\Delta\mid n_1-n_2$, so $s'\Delta\le 2N$ off the diagonal up to short box factors. At fixed $n_1,s',\Delta$ and label, $n_2,m$ are each in one class modulo $s'\Delta$. The long length exceeds $N$, so the count for the discarded intersections of the two main moduli on p. 17 applies. There are no other cross-column intersections after coloring and sharing $q$. The other discarded cases, including short variables sharing a prime and excessive numbers of prime factors, use the same one-class counts and base moments. One may truncate the prime counts of $s_0,q,r_1,r_2$ at $v^{1/3}$, using $e^{\omega_0(j)}\le\tau(j)^2$ for the number $\omega_0(j)$ of distinct prime divisors. In the comparison terms this uses the reciprocal divisor sums, and in actual terms the added divisor powers in the progression moments. In separating the two bins for either $r_i$, fix their two counts first.
4. The actual common zero frequency before ratio averaging is $1/[A'_1,A'_2]$ when $n_2/n_1=1\bmod s'\Delta$ and zero otherwise, with the short unit tests of the two columns. Restore the discarded short pairs as on p. 17. The coprimality with the opposite $r_i$ away from the intersection has the same reciprocal prime gain after summing $r_i$. The ratio modulus including the fixed class is

```math
F\Delta s_0q\le N e^{-3\sqrt v},
```

even at the upper end $s\le\nu-\theta-\tau_*$, since $\Delta\le e^{v^{1/16}}$ and the fixed and box losses are smaller than the available margin. Thus Lemma 5.6 applies with the fixed class on the first variable and ratio one also modulo $F$. As there restore the second short class using the small-conductor estimate. This gives the missing factor $1/\varphi(s'\Delta)$ and hence the same common density. In summing the ratio estimate, at fixed $F\Delta s'$ and $\Delta$, the splits into $s_0,q$ and the labels cost at most $(2k)^{2v^{1/3}}$ on the retained set. The truncated divisor weights, powers of $\Delta$, reciprocal sums over $r_i$ and this last cost together are below $\exp(\sqrt v/10)$ by (D1) and $v\ge 2^{8000J k^2}$. They fit the saving $\exp(-\sqrt v/2)$ in (15). This avoids using a pointwise power loss on an estimate with only a subpower saving. For the prime-product version the required ratio and fixed-class estimates follow from [the short prime character argument](switch-distribution.md#large-complete-moduli) with $N\ge x^{.14}$ up to box factors. In the Heath–Brown case $N^{1/8}/2\ge x^{1/128}$ as usual.

Consequently the comparison terms and restored zero frequencies cancel with the same error budget $R_*\exp(-v^{1/16}/16)$ as in Lemma 5.7.

## The shared correction and the second square

In the actual square strip the retained $\Delta$ and write $r_1=ab_1,\ r_2$ for the coprime remainders. Keep their allocation, the two short residues at $\Delta$, the coloring, and the dyadic and Fourier data fixed. Reuse the ideal lengths above. Set

```math
t=(n_1-n_2)/s'\ne0,\quad K=N/S,\quad
 L=\Delta a b_1r_2s',\quad H=R^2S/M,\quad J_0=q\Delta .
```

The nonzero Poisson frequency $h$ is cut off at $a_0^3 H$, $a_0=x^{10^{-18}}$, with no extension if this leaves no frequencies. The CRT class of the rescaled long variable divided by $L$ is congruent modulo one to

```math
\frac{\mathfrak a}{L n_1}
 +\frac{\mathfrak a t\,\overline{\Delta a b_1 n_2}}{r_2 n_1}
 +\frac{(u'-\mathfrak a)\overline{(L/q)n_1}}q
 +\frac{(m_0-\mathfrak a\overline{n_1})\overline{L/\Delta}}{\Delta}.
                                                               \tag{3}
```

Here $m_0$ is the fixed common class at $\Delta$. In this application it is just $\mathfrak a\overline{n_1}\bmod\Delta$. We may retain this last correction even when it vanishes. For the first two fractions use the signed Bézout calculation with $D_1=\Delta a b_1,\ D_2=r_2$ and shared modulus $s'$. At $q$ both columns need exactly the same correction since $n_1=n_2\bmod q$. The last two fractions supply the indicated CRT projectors.

The real phase has size at most $|\mathfrak a| a_0^5/(MN)$ after multiplying by the frequency. Its removal costs at most $R_*x^{-1/3}$, since the unweighted count after the Poisson factor divided by $R_*$ is at most $H$ times the small losses, with $H<x^{.187}$. For the other correction fractions freeze $j=h\bar a\bmod J_0$. Neither $h$ nor $t$ must be a unit. The only inner variables are $a,h$. Take as outer records $q,u,t,n_1,n_2,b_1,r_2,j$, together with the fixed data. The modulus $s_0=(n_1-n_2)/(qt)$ and all its support restrictions are now outer data.

For $c=n_1r_2,\ z=n_2 b_1$, after the same Mellin separation as in [the earlier calculation](../triple/distribution.md#the-second-cauchy-inequality), the inner sum becomes

```math
I(c,z,j)=\sum_{\substack{a,h,\ h=ja\ (J_0)\\(\Delta a z,c)=1}}
    u_0(a,h)\ e\left(\frac{\mathfrak a t h\,\overline{\Delta a z}}c\right).
```

The notation suppresses the dependence on $t,q,\Delta$. Preserve $(a,J_0)=1$ in the coefficient. The first column requires $(a,n_1)=1$, and disjointness of the stripped factors requires $(a,r_2)=1$. These are included in the inverse. Disjointness from $b_1,s_0,q$ follows by color. As before $(a,n_2)=1$ is unnecessary. The remaining terms of the gcd follow from the original unit tests, disjoint factors, and coprimality of the short variables. In particular $u_0(a,h)$ is independent of $c,z$. The outer label corrections can be summed before Cauchy since all labels multiply this same inner sum.

For each $t$, count $O(N^2/|t|+N)$ short pairs. For each pair $q$ is a divisor of the nonzero integer $(n_1-n_2)/t$, so its number of choices is bounded by a divisor power. Summing over $|t|\le2K$ and including the $j$ choice and other variables gives

```math
Q N^2 E R
```

outer records up to small losses. The factor $Q$ is for $j$. At fixed $t,q,c,z$ the number of distinct decompositions before projecting is at most $\tau(c)\tau(z)$. After Cauchy use unrestricted smooth rectangles in $c,z$ for the sum of squares $\mathcal N$, retaining the sum over **all** $q,t,j$ in their ranges. For the resulting nonzero frequency term $R_1$, this gives

```math
\frac{|R_1|^2}{R_*^2}
 \ \lesssim\
 \frac{QN^2 ER}{(MN^2/S)^2}
            \left(\frac M{R^2S}\right)^2\mathcal N
 =\frac{Q}{AR^2N^2}\mathcal N .                               \tag{4}
```

The notation absorbs the losses specified below.

Opening the square and summing over $j$ imposes $J_0\mid ha'-h'a$ with multiplicity one by the quotient identity. At zero determinant there are $O(AH(1+\log(2x)))$ proportional quadruples up to cutoff factors. **Here we must pay for all $Q$ moduli** since the short-pair restriction has been removed. The contribution to (4) is thus bounded, up to small losses, by

```math
\frac{Q}{AR^2N^2}\cdot KQ\cdot (NR)(NE) AH
 =\frac{Q^2 K H}{A}
 =x^{2\beta-d+4\theta-1}\le x^{-.00018}.                        \tag{5}
```

At nonzero determinant, (3) gives a complete sum of the form [Peng (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26) with entries and lengths

```math
(u_1,v',w',c,z)=(\Delta a a',1,\mathfrak a t(ha'-h'a),n_1r_2,n_2 b_1),
 \qquad (U,V',T',C,D')=(A^2,1,KAH,NR,NE).
```

The gcd condition is precisely $(u_1 z,c)=1$. The coefficient norm is $\lesssim\sqrt K\,A H$. Indeed the nonzero determinant determines $q$ up to its divisors. For fixed $u_1,v',w'$, the factorizations of $u_1/\Delta$ and $t\mid w'$ cost divisor powers. The line multiplicity at $a,a'$ is at most $1+O(H\gcd(a,a')/A)$ up to cutoff losses. As in [the determinant count](../triple/distribution.md#counting-determinants), sum over the first representations to obtain

```math
\|B\|_2^2\lesssim KH^2\left(A^2+\frac{H}{A}
                  \sum_{a,a'\le2A}\gcd(a,a')\right)\lesssim KA^2 H^2 .
```

Here $H/A<x^{-.026}$ on the ideal lengths. The number of labels at any modulus has already been absorbed as a divisor power.

## Spectral evaluation

The ideal level and natural dual length are $L_0=UV'=A^2,\ P_0=V'C/D'=A$. If any nonzero frequency survives the cutoff, then $A>x^{.025}$, by the bound on $H/A$. We have $C/\sqrt U=x^{\beta+\theta-d}>x^{.17}$ and $T'/L_0\le x^{-.026}$. Thus [Peng (22), averaged form](https://hexagonmath.org/pdf/2612.00039v1#page=26) applies up to the prescribed cutoff since $1/2<375/512$. Its Poisson zero is covered by $T'\le L_0$ and $P_0\ge1$. The main prefactor times the norm inserted in (4) is at most

```math
\frac{Q}{AR^2N^2}\,(NE)A^2\sqrt{A}\,\sqrt K\, A H
   =\frac{Q A^{3/2} R\sqrt{SN}}x
```

up to small losses. Therefore the spectral exponent in (4) is

```math
2\theta+\frac32d+\frac{\xi+\beta}{2}-1+
          \frac7{64}\left(2\beta+2\theta-\frac{31}8 d\right)_+ . \tag{6}
```

The ordinary branch is below $-.026$, the exceptional branch below $-.006$. In deriving these bounds from (2), use $\xi\le\min(.568,\beta)$, $\beta\le.591885$. Shared.lean verifies (5), both branches of (6) and the auxiliary length inequalities with real arithmetic.

For clarity, apply [the three-factor loss accounting](../triple/distribution.md#size-of-the-discarded-factors) with $b_0=x^{10^{-26}},\ a_0=x^{10^{-18}}$. There are now fewer allocations at $\Delta$. The extra count of divisors of $(n_1-n_2)/t$ is one application of (D2). The label sum is over one modulus, and the product $s'=s_0q$ has a ratio of endpoints at most four. With $r_2$ also of ratio at most four, the total log-width for $hM/L$ is still at most $8\log 2$, since there are no separate $q_1,q_2$ factors. The Mellin integral costs at most $a_0^{12}$ before squaring. The length changes of $U,V',C,D'$ fit $b_0^{20}$ each and of $P_0$ fit $b_0^{60}$, the cutoff of $H$ costs $a_0^4$ per occurrence, and the complete-sum cutoff $10a_0^3\max(1,P_0)$ remains within $L_0^{375/512}$. The spectral lengths and kernel parameter $Y\ge10^7$ in [Peng Appendix B](https://hexagonmath.org/pdf/2612.00039v1#page=28) therefore have room for these perturbations. All scalar losses in (4), apart from the transform, fit $b_0^{1000}$, the determinant and norm calculations fit $a_0^{15}$ each and the spectral estimate per unit norm fits $a_0^{10}$ as in the three-factor proof. In particular $a_0^{200}$ suffices on each power saving. Taking the two square roots still gives a power saving larger than $x^{-\tau_*/4}$.

The same Type I and Type II box estimates and absolute sum of box and Fourier costs as in [the two-factor proof](../local/distribution.md#3-dependence-on-the-classes-and-conclusion) now give the two claimed estimates. This conclusion is a paper transfer of the cited inputs. In particular changing the first Cauchy inequality does not remove the dependence on the progression and spectral calculations in [Peng v1](https://hexagonmath.org/pdf/2612.00039v1).
