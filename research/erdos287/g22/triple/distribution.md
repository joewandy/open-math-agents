# Three factors in a progression with several roots

This is the analytic part of the [eleven-group argument](README.md). It uses [Peng, version 1, §§5 and A–B](https://hexagonmath.org/pdf/2612.00039v1#page=10) and the [earlier changes to the classes and size budget](../local/distribution.md). The new step is a use of [Maynard's extra factor in Cauchy](https://arxiv.org/pdf/2006.07088v1#page=5) when the auxiliary moduli carry **different roots**. After the first square we freeze a single quotient of two of the remaining variables, even at moduli sharing factors with a short difference. This allows the averaged estimate on the exceptional spectrum to be used for Type II as well as the ordinary spectral estimate. The result does not follow by substituting new levels into Peng's Theorem 5.1.

## Claim

Use the statement (D) of [the earlier distribution argument](../local/distribution.md#estimate-used) with these changes.

* Use $k=11\cdot2^{25000},\ J=25004$, $b=.566$ and $0\le\theta\le .0104$.
* We need (D) only for the particular coefficient $\lambda$ in the counting argument. It is the upper Rosser weight of level $X^{.56599}$ on primes from $X^{10^{-12}}$ to $X^{1/4}$ times the short Selberg sieve on smaller primes, divided by $\mathcal A=(100\log X)^{4\cdot10^{18}}$. The short divisor has size at most $X^{.000004}$ and coefficient at most $3^{\omega(d)}$. The two endpoints $x$ used have $X\le x\le 10DX$, with $D$ as in the geometry. The coefficient is on the product of these coprime divisors.
* Keep the error $x\exp(-v^{1/100}/4)$ with $v=\log x$. The assumptions on $F$, the roots and $\gamma$ are unchanged.

We use (D1) and (D2) of the earlier argument. Their numerical comparisons still hold, in particular $10^6 b'(k+3)H<k^{1.1}$ there. We use the earlier treatment of small moduli, rough expansion, boxes and comparison to the fixed class, including the zero-free input. Write $\tau_*=5\cdot10^{-11}$, and use $x^\xi$ for the main modulus scale with $.5-\theta-\tau_*\le \xi\le.566$. Here and below ideal exponents ignore the dyadic and smoothing displacements, accounted for at the end.

## Two types of box

Normalize the exponents of the Heath–Brown variables to sum one. If any one is at least .43, it is a smooth factor and we use Type I. Otherwise a subproduct has exponent $\nu\in[.08,1/3]$. Indeed if none does, the terms below .08 sum to less than .08 by stopping at their first crossing. At most two terms exceed $1/3$ and the total would be below .94.

For Type I keep the two-factor split at capacities $x^{.206},x^{.36}$, available by the [two-bin argument](../local/count.md#long-range). With $.43\le m\le\xi+\theta,\ \xi-.36\le\rho\le.206,\ s=\xi-\rho$, use the **fixed** estimate in (22). In the notation of [the earlier table](../local/distribution.md#1-grouping-the-variables-and-splitting-the-main-modulus), the diagonal and Poisson-zero exponents are below $-.019$ and $-.11$. The ordinary and exceptional fourth-power exponents satisfy

```math
B_1=5\theta+4\rho+s-1-m\le-.194,\qquad
 B_1+(7/32)(2s-\theta)<-.036 .
```

Also $s-\theta/2>.27,\ \rho>\theta,\ 2\theta+2\rho+s<1,\ 2\theta+s<m$, and $\theta+1-\xi<2m$. These give the two spectral length tests and the coefficient norm tests on Peng pp. 13–14. There is no requirement $P_0\le L^{375/512}$ with the fixed estimate. As there, a longer smooth factor than the upper endpoint gives only the discarded Fourier tail, allowing for the cutoff loss.

## Splitting the weight for Type II

Write $N=x^\nu,\ M=x/N$ for the short and long lengths. Use the following factorization, separately in each box. For the main modulus write

```math
s_0 r,\qquad r=ab,\qquad
     S=x^s,\ R=x^\rho,\ A=x^d,\ E=x^f
```

for the four lengths $s_0,r,a,b$, so that $R=AE$. Here $a,b$ denote factors, and we use $\mathfrak a$ for the fixed integer main residue after rescaling. Put $\xi=s+\rho,\ \beta=\nu+\rho$. We need

```math
s\le\nu-\tau_*,\qquad
 2\beta-d\le .9436,\qquad
 2\beta+3d\le 1.8872.                                      \tag{1}
```

Let $c=.9435,\ \eta=10^{-7}$. Take ordered dyadic prime boxes meeting the Rosser support. Their upper endpoints $P_i$ satisfy $P_1\cdots P_{i-1}P_i^3\le (x^c)^{3/5-50\eta}$ at every odd slot, since $.56599<c(3/5-50\eta)$ absorbs $2^{10^{18}+2}$. For $\nu\le c/3$ use the placement method of [Pascadi, Proposition 5.2](https://arxiv.org/pdf/2505.00653v2#page=24) with scale $x^c$, parameter $\eta$ and short length $N$. Pad to six slots with ones if necessary. The [real packing proof](packing.md) below uses slightly different slack and also handles repeated endpoints. It applies to the ordered upper endpoints as all the placements in Lemma 5.3 and the ensuing greedy algorithm use only their order, the odd-slot inequalities and the resulting squared-slot inequalities. No primality or strict order is used in the placements. Write $s_0,a,b$ for the three bins in order. For comparison, the bounds targeted by his (5.3) are

```math
s_0\le Nx^{-c\eta},\qquad
 N^2ab^2\le x^{c(1-\eta)},\qquad N^2a^5b^2\le x^{c(2-\eta)}
```

on their upper sizes. We use directly the bounds in [the packing proof](packing.md), which imply (1) after putting the short Selberg divisor into the third bin.

For $c/3\le\nu\le1/3$, take $b=1$ as a bin and use the two capacities $s\le\nu-10^{-6},\ d\le.566-\nu+10^{-6}$. This includes the short sieve by reserving its size first in the larger bin. Then $2\nu+d\le.566001+1/3$ and $2\nu+5d\le 2.830005-c$, sufficient for (1).

Expand the ordering and strict cutoff tests for each assignment by the finite Fourier expansion of [Peng pp. 7–8](https://hexagonmath.org/pdf/2612.00039v1#page=7) as in [the two-bin proof](../local/count.md#long-range). The coefficient of each bin is bounded by $\tau^{10^{18}+8}$ on squarefree inputs, where $\tau$ counts divisors. The expansion has absolute scalar mass at most one after dividing by $\mathcal A$. Subdivide the three bin lengths dyadically and separate the main interval test on their product by the same integer log coding as for two bins. Use the induced interval $R\le ab<4R$, where $R=AE$, without imposing any further dyadic test on $ab$.

### Keeping the factors disjoint

Independently give every prime in the finite ranges one of four colors with equal probabilities. Restrict $s_0,a,b,q$ to squarefree numbers in their respective colors, multiplying each coefficient at $j$ by $4^{\omega(j)}$. Averaging gives exactly the original sum with all four factors disjoint. The new powers cost at most two extra divisor powers per coefficient, covered by the margin in (D1) and (D2). The estimate is uniform for each coloring. In the first Cauchy inequality retain the support of $s_0$, including its color. This ensures it stays coprime to both columns. In particular, no Möbius divisor for an intersection of $s_0$ and $r$ has to enter the final exponential sum.

## First square

Follow [Peng, Lemmas 5.4–5.7](https://hexagonmath.org/pdf/2612.00039v1#page=15), with the preceding restrictions. Cauchy in the long variable and $s_0$ leaves the sum of squares of the columns over the smooth long majorant and these $s_0$. In the notation here its target scale is

```math
R_* = MN^2/S .
```

The two copies of $r$ have the same lengths and their two-factor coefficients combine to a divisor-bounded coefficient on $r$ for this step. Any fixed coloring remains independent of the short and long variables.

Here are the checks for the changed ranges. The factor $N/S\ge x^{\tau_*}$ is what is used in the progression moment (Lemma 5.5). The short side has a factor at least $N^{1/8}/2\ge x^{1/128}$ in Lemma 5.6. In Lemma 5.7 the mixed Poisson modulus $u s_0 q_1r_1$ with $u\le\exp(v^{1/16})$ is below $x^{.58}$, while the long length exceeds $x^{.66}$. The 100 integrations by parts therefore still give a power saving with room for all moduli. In the actual square the large intersection of two main factors divides $n_1-n_2$ after multiplication by $s_0$. An auxiliary intersection has product with $s_0$ at most $2QS$ up to dyadic changes, smaller than the long length. Thus the two individual class counts on p. 17 still apply. The ratio modulus $F\Delta s_0$ is below $N e^{-3\sqrt v}$ for the retained intersection $\Delta\le\exp(4v^{1/16})$.

The zero frequency and the two comparison terms use exactly the same restriction on $s_0$. All their errors after the unit classes are restored are bounded in absolute value as in Lemma 5.7, so restricting $s_0$ in those sums is harmless. No positive lower bound on its exponent is needed here. The lower bound on $s$ used in Peng's nonzero-frequency norm calculation is replaced below. If the truncation in the number of prime factors of $r_i$ is used, separate the counts on $a_i,b_i$ first at logarithmic cost. The mixed term, zero frequency and discarded configurations therefore have the error of Lemma 5.7 with the same scale.

## A quotient for the auxiliary classes

In the actual square fix the retained cross-column intersection $\Delta$, its allocation, and the two short residues modulo it. Strip its primes from the columns as on [Peng p. 17](https://hexagonmath.org/pdf/2612.00039v1#page=17). Reuse letters for the coprime remainders. The first $r_1=ab$ has lengths $A,E$ up to the small factors, and the second is left as $r_2$. Set

```math
t=(n_1-n_2)/s_0\ne0,\qquad K=N/S,\qquad
 J_0=\Delta q_1q_2,\qquad H=Q^2R^2 S/M .
```

Thus $|t|\le 2K$ up to interval factors. The Poisson cutoff is $a_0^3 H$ with $a_0=x^{10^{-18}}$ as in Peng's Appendix B. We do **not** enlarge it to $Q^2$. An empty nonzero range contributes nothing.

In the CRT decomposition on p. 17, the small real phase can be dropped. Indeed its individual cost is at most $|\mathfrak a|a_0^5/(MN)$, and the count before this saving relative to $R_*$ is at most $H$ times the divisor and cutoff losses. Here $H=x^{2\theta+2\rho+s+\nu-1}<x^{.18}$ by (1) and $\xi\le.566$. The remaining inverse phase at frequency $h$ is

```math
e\left(\frac{\mathfrak a t h\ \overline{\Delta q_1 a b n_2}}
                         {q_2 r_2 n_1}\right).                   \tag{2}
```

Here and below the bar denotes the multiplicative inverse for the indicated denominator.

The other three terms in that decomposition are retained. Their coefficients after multiplication by $h$ depend on $a,h$ only through

```math
j=h\bar a\bmod J_0 .                   \tag{3}
```

Indeed the corrections at $q_1,q_2$ have $r_1$ once in their inverted product, and the last one inverts $q_1q_2r_1r_2s_0$ modulo $\Delta$. All factors besides $a$ are fixed for these corrections. The long class modulo $\Delta$ is fixed by the stripped data and short residues. The inverse in (3) exists by disjointness. Neither $t$ nor $h$ needs to be invertible. In particular the two auxiliary root labels stay distinct inputs even though only one class is frozen.

Separate the smooth Fourier weight $M\widehat\phi(hM/(\Delta q_1q_2 a b r_2 s_0))/(\Delta q_1q_2 a b r_2 s_0)$, allowing the fixed rescaling of $M$. Use Mellin separation on signed dyadic $h$ as in Peng p. 13. Its size factor is $M/(Q^2R^2S)$ up to the small losses. At fixed Mellin parameters, $s_0=(n_1-n_2)/t$ is known **outside** the inner sum. In particular the interval and support tests on $s_0$ do not involve $a,h$.

## The second Cauchy inequality

Fix as outer data $t,q_1,q_2,n_1,n_2,b,r_2,j$, with all the fixed small data understood. Put $c=n_1 r_2,\ z=n_2 b$. The remaining sum is of the form

```math
I(c,z,j)=\sum_{\substack{a,h\\ h\equiv ja\ (J_0)\\
                    (\Delta q_1 a z,q_2 c)=1}}
         u(a,h)\,
       e\left(\frac{\mathfrak a t h\ \overline{\Delta q_1 a z}}
                       {q_2 c}\right).                        \tag{4}
```

The dependence of $I$ on $q_1,q_2,t$ is implicit.

To verify (4), the conditions $(a,n_1r_2)=1$ are part of the indicated inverse. Coprimality with $b,s_0,q_1,q_2$ is automatic by color. Coprimality with $\Delta$, bounds on prime counts and any fixed factors can be imposed in $u$. In particular retain $(a,J_0)=1$ in this coefficient even after enlarging the rectangle. The short $n_2$ need not be a unit modulo $a$. The remaining restrictions on $n_1,n_2$, including $(n_1,n_2)=1$, are outer restrictions. The components of the displayed gcd that do not involve $a$ already hold because of the original two unit tests, pairwise disjointness of the stripped factors and coprimality of the short variables. The combined coefficient $u$ is independent of $c,z$ and can be taken independent of the two auxiliary labels. Sum the label weights before applying Cauchy, at divisor cost.

For each $t$ the number of short pairs is bounded by $O(N^2/|t|+N)$. The count of outer records is therefore at most

```math
Q^4 N^2 E R
```

up to small losses. Here $Q^2$ is for the auxiliary moduli and $Q^2$ for (3). At given $c,z$, the choices of $n_1,r_2,n_2,b$ cost at most $\tau(c)\tau(z)$. Each remaining restriction can be discarded in the nonnegative sum of squares after this projection. Majorize the $c,z$ ranges by smooth rectangles as in Peng Appendix A, subdividing a product of dyadic intervals if necessary. Let $\mathcal N$ be the resulting sum of $|I|^2$ over $t,q_1,q_2,c,z,j$. For the total nonzero frequency term $R_1$, Cauchy gives

```math
\frac{|R_1|^2}{R_*^2}
 \ \lesssim\ \frac{Q^4N^2ER}{(MN^2/S)^2}
            \left(\frac{M}{Q^2R^2S}\right)^2\mathcal N
       =\frac{\mathcal N}{A R^2 N^2}.                         \tag{5}
```

We state the small losses in $\lesssim$ below.

## Counting determinants

On opening (4), $j$ has multiplicity one and the condition is $J_0\mid h a'-h'a$. A zero determinant uses at most $O(AH(1+\log(2x)))$ quadruples, apart from cutoff and strip factors. Indeed write $a,a'$ as multiples of a coprime pair with maximum $m$, then $h,h'$ are proportional to the same pair. Sum the bound $2m\cdot 2A/m\cdot 2H/m$. If $H<1$ the bound uses the actual cutoff and is absorbed by the indicated cutoff factor. This costs at most

```math
\frac{K Q^2 (NR)(NE) A H}{A R^2 N^2}
       =\frac{KQ^2 H}A
       =x^{2\beta-d+4\theta-1}                               \tag{6}
```

in (5), up to small factors.

The remaining terms have the complete-sum form $e(w\overline{u z}/(v' c))$ of [Peng (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26), with

```math
(u,v',w,c,z)=
 (\Delta q_1 a a',\ q_2,\ \mathfrak a t(h a'-h'a),\ n_1r_2,\ n_2 b).
```

The gcd test is precisely $(u z,v' c)=1$. This subtraction of inverses holds even if $a,a'$ share factors. Denote the ideal lengths by

```math
U=QA^2,\quad V'=Q,\quad T'=K A H,\quad C=NR,\quad D'=NE.       \tag{7}
```

Write $B_{uv'w}$ for the coefficients after summing the representations. We have

```math
\|B\|_2\lesssim \sqrt K\, A H.         \tag{8}
```

For a fixed $u,v',w\ne0$, the choices of the factorization of $u/\Delta$ and $t\mid w$ cost divisor powers. At a given $a,a'$, the number of representations on a line is at most $1+O(H(a,a')/A)$, where $(a,a')$ denotes their gcd. Count one representation freely and charge this multiplicity. For a fixed nonzero determinant, the choices of $q_1,q_2$ divide that determinant by (3), hence cost divisor powers only. Thus the square of the norm is bounded, apart from small factors, by

```math
K H^2\left(A^2+\frac{H}{A}\sum_{a,a'\le 2A}(a,a')\right).
```

Use $\sum_{a,a'\le 2A}(a,a')\le4 A^2(1+\log(2A))$ and $H/A\le x^{-.014}$ by (6) and (1). This also treats the case $H<Q^2$. The argument uses no uniformity of a short interval of frequencies in residue classes.

## The spectral estimate

The spectral level is $L_0=UV'=Q^2 A^2$, and $P_0=V'C/D'=QA=\sqrt{L_0}$. Thus the averaged exceptional estimate applies since $1/2<375/512$. Also $T'/L_0=KH/(Q^2 A)$ is smaller than (6), and $C/\sqrt U=x^{\beta-d-\theta/2}>x^{.17}$ by (1) and $\beta\ge\xi\ge .5-\theta-\tau_*$. If a nonzero frequency occurs then (6) and the cutoff imply $A>x^{.014}$ even allowing for perturbations. These bounds guarantee the length checks, including $Y\ge10^7$ in Appendix B, at the retained frequencies.

The nonzero dual frequencies in (22) contribute to $\mathcal N$ at most

```math
D'U\sqrt{V'P_0}\ \|B\|_2
 \max\left(1,\left(\frac{C^2V'}{L_0^{31/16}}\right)^{7/64}\right)
```

up to small losses. Its Poisson zero costs at most $D'\sqrt{U T'}\,\|B\|_2$ in the same convention and is covered by $T'\le L_0,\ P_0\ge1$. Insert (8) and (7) in (5). The ordinary term is

```math
\frac{(NE)(QA^2)\sqrt{Q\cdot QA}\sqrt K\, A H}{A R^2N^2}
    =\frac{Q^4 A^{3/2} R\sqrt{SN}}x .
```

Hence the final exponent before perturbations is at most

```math
4\theta+\frac32d+\frac{\xi+\beta}{2}-1+
 \frac7{64}\left(2\beta+\theta-\frac{31}8(\theta+d)\right)_+ .
                                                               \tag{9}
```

The two branches are below $-.0007$ throughout (1) with $0\le\theta\le.0104,\ \xi\le\min(.566,\beta)$. The exponent in (6) is at most $-.0148$. For example for the exceptional branch fix $\theta,\xi,\beta$ and increase $d$ to $(1.8872-2\beta)/3$. This increases the expression. The resulting affine bound increases in $\beta$, even with $\xi$ held fixed, and $\beta\le .58975$ by (1). Substitute the three upper endpoints. The ordinary branch follows immediately from $2\beta+3d\le 1.8872$ and $\xi\le\beta$.

## Size of the discarded factors

We detail the losses for (5)–(9) since this part changes the norm estimate of [Peng pp. 18–20](https://hexagonmath.org/pdf/2612.00039v1#page=18). Put $b_0=x^{10^{-26}}$, $a_0=x^{10^{-18}}$ for this accounting. At the stated scale $\exp(v^{1/1000})<b_0,\ b_0^{10^6}<a_0$. We use (D2) with this smaller right side in the changed calculation. In its proof $10^6(k+3)H_{\rm ord}\,k^{-1.2}<10^{-100}$ with $H_{\rm ord}=100(10^{18}+20+J)$. The logarithms of all other factors together are at most $2^{2k^{1.3}}+10^4 v^{7/12}<10^{-30}v$ by (D1)'s scale assumption. All powers below apply after the normalization by $\mathcal A$.

* The fixed factors and choices at $\Delta$, the auxiliary labels, the rescaling of $M$, and any one of the divisor or assignment bounds are each covered by $b_0$, as in (D1), (D2) and Appendix B. The use of the colors costs at most two divisor powers. Even with the allocations of $\Delta$ to the three new bins there are at most $(100 k^2)^{\omega(\Delta)}\Delta^2$ records at this divisor. The earlier estimate applies with $100 k^2$ in place of $8 k^2$. No count of colorings is taken. Each of the extra dyadic, prime-count and interval separations outside the original tuple expansion costs at most $(100v)^{20}$ in total per type of separation. For (4), the smooth transform on signed dyadic $h$ has the Mellin separation of Peng p. 13, with absolute integral cost at most $a_0^{12}$. It is a function of a quotient of lengths times the product of the separated variables to powers $1,-1$. Center logarithmic variables at geometric means so the spread of the quotient is at most eight factors of two. The normalized argument after extracting the scales is at most $a_0^4$. Up to $a_0^{12}$ this leaves weights of modulus one on the factors.
* In (5) the enlarged ranges, normalization of the Fourier term, the first factor of Cauchy, the coefficient weights and the projection to $c,z$ cost below $b_0^{1000}$, apart from the stated Mellin integral which is squared here. For instance the product preimage count uses two divisor bounds on arguments at most $x^3$. The integration can be taken outside the square by using the uniform bound on each separated term. The four lengths $U,V',C,D'$ each change by at most $b_0^{20}$, allowing all stripped factors, interval changes and smooth rectangles. This also covers subdivision at the endpoints of a product of dyadic ranges.

* In (6) and (8), the enlarged cutoff costs at most $a_0^4$ for each $H$, of degree at most three in any count. Each count uses fewer than 100 individual divisor bounds, length displacements and logarithmic factors, including after squaring the coefficients. Here $H/A$ stays below one. Take $a_0^{15}$ in either bound. The corresponding increase in $T'$ is at most $a_0^4$. In (22), $P_0$ changes by at most $b_0^{60}$. Truncate at $10a_0^3\max(1,P_0)$ as on Peng p. 28, well below $L_0^{375/512}$ at the perturbed lengths. All of $P/L_0,T'/L_0$ are at most one including the length changes. In the exceptional factor and prefactor of (22) the exponents of the perturbed lengths are at most four in absolute value. The constant, $\tau(l)$, logarithms and dyadic costs are covered by $b_0^{100}$. Thus even $a_0^{10}$ covers the losses on the estimate per unit norm, including the zero frequency.

In particular $a_0^{200}$ more than covers the extra factors on each power-saving term. This leaves a power saving larger than $x^{-\tau_*/4}$ even after taking the roots in both Cauchy steps. The discarded tails, initial smooth strips, short character estimates and final sum of the boxes use [the same size comparisons](../local/distribution.md#3-dependence-on-the-classes-and-conclusion) as before. In particular the additional polynomial powers of $v$ fit inside $\exp(v^{1/100})$, and $v^{1/30}/4$ and $v^{1/16}/40$ exceed $15v^{1/100}$. This gives (D) as claimed, subject to the analytic inputs named above.
