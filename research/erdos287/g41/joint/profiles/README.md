# A common profile test across all eleven groups

**Three-group confinement would force a negative contribution below $-1.2878\,T^2/11$ from primes paired with a signed score on products of at least four primes.** On the same hypothesis the ordered pair sum of that restricted score with itself must exceed $.4282\,T^2/11$, more than **2.192 times** its squared signed mass divided by eleven. Either opposite bound would suffice for separation. Both remain open. These are conditional paper deductions using the distribution arguments below.

A simpler score on *all* composites gives a larger ratio of 2.9508. Its pair correlations recover those of primes up to a known offset, so that test repackages the prime question. The restriction to lengths four and above uses the signs, common marginal budgets and a one-sided estimate on the shorter products. This yields a different sufficient estimate.

## 1. A signed score with a computable second moment

Use [the original sample](../../direct/Coupled.md), its brackets $\langle\ \rangle$ including $P^2$, and its common exceptional-prime reservation. Every label is evaluated at the same $n$. Put $m=\langle1\rangle$, $I_i=1_{T_i\ {\rm prime}}$, $H_i=\langle I_i\rangle$, $H=\sum H_i$, $T=kd$, $K=k/11$, and $C_g=\sum_{g_i=g}I_i$. Use the scale, wheel, harmonic estimates and $V=\log X$ of [Mask](../../bias/Mask.md). Set
\[
 R=.474,\quad \eta=10^{-8},\quad Y=X^\eta,\quad
 L=V\mathcal M(Y),\qquad
 \mathcal M(y)=\prod_{p\le y}(1-1/p).
\]
Write $B(t)$ for squarefreeness with every prime factor above $Y$. For $u\ge0$ let $\mathcal D(u)$ consist of the squarefree integers through $X^u$ with every prime factor above $Y$, including 1. Define
\[
 S(u)=\sum_{b\in\mathcal D(u)}1/\varphi(b),\quad S=S(R),\quad a=L/S,
 \qquad
 Z(t)=\frac{B(t)}{S}\sum_{b\in\mathcal D(R)}
     \prod_{p\mid b}\frac{1-p1_{p\mid t}}{p-1}.
\]
Use $h(t)=Z(t)-1_{\rm prime}(t)$ on the sample. This is exactly zero at primes because $t>X$. Equivalently evaluate $Z$ on eligible composites only. Let $u(t)$ denote $h$ restricted to lengths two and three and $f=h-u$ its part on lengths four and above. Both vanish off eligibility. The letter $u$ as a score is separate from the real argument of $S$.

For scores $D,E$ let $M_D=\langle\sum_i D(T_i)\rangle$ and
\[
 W_r(D,E)=\frac{11}{T^2}\left\langle
 \sum_{i\ne j,\ g_j-g_i=r\bmod11} D(T_i)E(T_j)\right\rangle,\qquad
 X_r=W_r(I,I).
\]
These are ordered pairs, already in units of $T^2/11$. The diagonal is omitted even for $r=0$. The relative statistic of a signed score is $W_0(D,D)/(M_D/T)^2$. The square is taken **after** summing with signs. It is neither the sum of squares nor a denominator made from absolute mass.

### Coefficients

For all $0\le v\le R$ one has
\[
 v\le S(v)/L\le v+4.1\cdot10^{-7}.
\]
Indeed the harmonic sum through $X^v$ is between $vV$ and $1+vV$. Split an integer into a $Y$-smooth and a $Y$-rough integer. The full smooth reciprocal sum is $1/\mathcal M(Y)$. Grouping rough powers by their radical bounds the rough reciprocal sum above by $S(v)$. This gives the first inequality.

For the other direction truncate the smooth sum at $X^{40\eta}$. Under normalized reciprocal weights the expectation of the power $1/\log Y$ of the smooth integer is at most $e^{12}$. Its logarithm is at most
\[
 \sum_{p\le Y}\frac{p^{1/\log Y}-1}{p(1-p^{-1+1/\log Y})}
 \le\frac{6}{\log Y}\sum_{p\le Y}\frac{\log p}p\le12 .
\]
Use $1-p^{-1+1/\log Y}>1/3$ and $e^x-1\le2x$ on $[0,1]$. The last sum follows from counting multiples of primes in the logarithm of $\lfloor Y\rfloor!$ with $\lfloor Y/p\rfloor\ge Y/(2p)$. The lost fraction is below $e^{-28}<10^{-12}$. Every squarefree rough $b\le X^v$ has $b/\varphi(b)<1+10^{-100}$ since it has fewer than $10^8$ factors above $Y$. Combine these smooth and rough terms inside the harmonic sum through $X^{v+40\eta}$.

Expand the centered products in $Z$ to obtain
\[
 Z(t)=B(t)\sum_{s\in\mathcal D(R),\ s\mid t}\mu(s)b_s,\quad
 b_s=\frac{s}{\varphi(s) S}
  \sum_{q\in\mathcal D(R-\log_X s),\ (q,s)=1}1/\varphi(q).
\]
Here $\mu(s)$ is the Möbius function. Thus $b_1=1$, $0\le b_s<2$ and
$|b_s-(1-\log_X s/R)|<10^{-6}$.
Indeed excluding primes of $s$ loses at most $\sum_{p\mid s}1/(p-1)$ of the unrestricted sum. Apply the bounds on both $S$ values, taking the upper bound on just the numerator for one direction and just the denominator for the other.

## 2. One full product and short divisors

Write $\epsilon=10^{-6}$. The estimates used below for distinct labels $i,j$ are
\[
\begin{aligned}
 |\langle I_i\rangle/d-1|&<\epsilon,\\
 |\langle Z_i\rangle/d-a|,\quad |\langle Z_i^2\rangle/d-a|&<\epsilon,\\
 |\langle Z_i Z_j\rangle/d^2-a^2|,\quad
 |\langle I_i Z_j\rangle/d^2-a|&<\epsilon,\\
 |\langle u_i Z_j\rangle/d^2-a\langle u_i\rangle/d|&<10^{-5}.
\end{aligned}                                                     \tag{1}
\]
Only the last line is needed for the additional projection in §5. The proof uses [Mask (2)–(7)](../../bias/Mask.md), [Survival §3](../../bias/Survival.md), [Short (2)](../../bias/Short.md) and [Fixed §3](../../bias/Fixed.md). They are paper inputs requiring independent review. No joint distribution of two complete products is assumed.

**Ordinary counts.** Use Mask's block upper and lower expansions on the one or two selected labels through $Y$, including avoidance of the reserved prime by ordinary residue counting. For signed divisor terms use the upper expansion on positive terms and the lower on negative terms to bound above, and exchange them for a lower bound. Above $Y$ the fixed divisors $s$ are separated from every row and block prime. The cost of summing absolute main coefficients against the residue probabilities is bounded by
\[
 4\prod_{Y<p\le X^R}(1+3/p)<10^{27}
\]
even in the square on one label, by the three choices for a prime in a union and the reciprocal product estimate of Mask. This preserves the block error below $10^{-70}$ before the common density factors. The largest exponent including a selected reservation is
$.025+2\cdot8197\eta+2R+10^{-12}<.974$.
The coefficient count of Mask §2 with two more mark rows still fits $10^8(1+V)^{2k+2}(10^9 k)^{\omega(q)}$ at a moving squarefree union $q$. Above $Y$ there are at most three possible assignments per prime and the two coefficients cost at most four. The rounding argument of Survival gives a negligible error even after normalization.

In the ordinary complete cycle at a prime $p>Y$, the local factor $(1-p1_{p\mid t})/(p-1)$ has mean zero and second moment $1/(p-1)$. For two distinct labels its cross moment is $-1/(p-1)^2$, because the two roots cannot both occur. Thus the large-prime factors for the first moment, square and distinct-label product are respectively
\[
 1/S,\qquad 1/S,\qquad
 S^{-2}\sum_{b\in\mathcal D(R)}(-1)^{\omega(b)}/\varphi(b)^2.
\]
The sum differs from one by less than $10^{-100}$ by the square tail. The small-prime factors are $Ld$ and $(Ld)^2$ with relative error below $2\cdot10^{-8}$ by Mask (2) and the reciprocal square tail, including the possible reservation. Repeated prime factors above $Y$ are negligible by Mask §2. The pointwise cost $2^{100000101}$ per score fits that saving even for two scores. This gives the unmarked lines of (1), with the prime estimate from Mask (7).

**One marked label.** First ignore the reserved prime on $j$ only. As in [the earlier switched bound](../../pair/switch/README.md), take a prime or a specified squarefree product of two or three primes above $Y$ at $i$, with fixed interval tests on the individual slots. A mark $s\mid T_j$ gives one unit class for $T_i$ since
$c_i T_i-c_j T_j=h_i-h_j$ at the very same $n$. At every selected prime the roots are distinct. Use the one-label small blocks at $j$. The largest complete exponent is
$.025+8197\eta+R+.00001<.4993$.
The fixed cuts are allowed in the proof of Short (2). In its product-box split both factors have size at least $Y$. The normalizing errors there are negligible with the same coefficient bound just used, absorbed by $\tau^{16k}$.

Write $D$ for this full mark and $M$ for its unrestricted integer count in the image interval divided by $|J_i|/V$. The mark alone gives $d M$ times the one-blank row ratio of Mask, while the pair gives $a d^2 M$ times the two-blank ratio. Indeed the partner root above $Y$ now costs $1/(p-1)$, so the centered local expectation is $-1/(p-1)^2$. This again gives the square-tail correction to $1/S$. Each ratio differs from one by less than $10^{-8}$. Other errors cost below $10^{-50}$ in the normalized formulas. For the block truncations the absolute coefficient sum against the unit probabilities above $Y$ is bounded by $2S<2\cdot10^8$. For the prime mark $M$ differs from one by less than $10^{-50}$ by Mask §4.

To include $u$ as the full mark use its expansion in the $b_s$ before applying the row ratios. On two or three factors the proper subsets have at most two slots. In each coefficient average over $q$ with nonnegative weights $1/(S\varphi(q))$ summing to one. The exclusions $(q,s)>1$ and the change from $s/\varphi(s)$ to one cost less than $10^{-100}$ pointwise. For a singleton the only new cut is $p\le X^R/q$. For a pair in a triple it is equivalently that the remaining prime is at least $T_i q/X^R$. Replacing $T_i$ in this cut by $X$ costs a single-coordinate strip of log thickness $.000001/k$ by Fixed §2. Its unrestricted mass is below $10^{-100}$ by the density bound $\eta^{-3}$ and Fixed's box estimate. Pricing such strips, or a uniform small pointwise remainder, against the absolute divisor expansion at $j$ costs at most $2S$ times the partner survival factor $Ld$, with the same negligible normalized discrepancies. There are at most eight subsets before averaging. The mark and pair now have a common unrestricted scalar $M$ up to negligible additive errors. Its magnitude is less than two by §3 for the mark alone. The row errors give the last line of (1).

To undo omission of $p_*$ at $j$ when present, the ordinary count with its single extra root gives
\[
 \langle B(T_i)1_{p_*\mid T_j}\rangle\le2Ld/p_*,
 \qquad
 \langle (Z_j^{\rm omit})^2 1_{p_*\mid T_j}\rangle\le4d/p_*.
\]
Use the proof of the ordinary estimates with the reserved root imposed, costing $1/p_*$, as in [Crossing](../../bias/Crossing.md). Here $Z_j^{\rm omit}$ ignores divisibility by the reservation in the small-prime test. Cauchy on this event with $|D|\le 2B$ gives a negligible change relative to $d^2$ since $p_*>k^2$. This avoids prime estimates with the reservation in the modulus.

## 3. Which factor lengths carry the signed score?

On primes $Z=1$ and on the remaining inputs $h=Z$. Hence $h^2=Z^2-I$ exactly. By (1), both $\langle h_i\rangle/d$ and $\langle h_i^2\rangle/d$ lie in $a-1\pm2\epsilon$. The following table instead uses each label's own $H_i$ as denominator. The intervals include the distribution allowances.

| Number of factors | Signed mean per prime | Second moment per prime |
|---|---:|---:|
| 2 | [1.45944, 1.45953] | [.85378, .85394] |
| 3 | [.08902, .09124] | [.00601, .01037] |
| 4 or more | [−.442, −.438] | [.245, .250] |
| All composites | [1.10969, 1.10972] | [1.10969, 1.10972] |

The two shorter lengths carry 77.47% to 77.89% of the composite squared score. The negative part has mass at least .43875 per hit, even dropping all possible negative values on the two shorter lengths. An upper bound by Cauchy is 1875, far too large to price the negative part accurately. For that upper bound use $W_i[1]<56200000$ from [Mask §3](../../bias/Mask.md), [Survival §4](../../bias/Survival.md) and [Fixed (1)](../../bias/Fixed.md), apply Cauchy to lengths four and above, and add .002 for lengths two and three. The absolute mass is at least 1.9872.

### Integration details

Replace the coefficient $b_s$ by $(1-\log_X s/R)_+$, with zero when the mark is too long. The pointwise error at length $r=2,3$ is below $(2^r-2)\epsilon$, since the empty term is exact and the full product is too large. At total log size 1, with increasing logs $v\le b$ or $v\le b\le c$, the resulting scores are
\[
 w_2=\min(v,R)/R,\qquad
 w_3=\min(v,1-2R,(1-R-c)_+)/R .
\]
For triples this follows by the four cases $v+b\le R$, $v+b>R$ with $b>R$, $b\le R<c$ with $v+b>R$, and $c\le R$. In the first case only the two singletons and their pair affect the empty term, and cancel it. At total $\xi$ replace 1 by $\xi$ in the triple formula. Both scores are nonnegative and bounded by one.

Use [Fixed (3)](../../bias/Fixed.md) at $q=1$ with its actual prime denominator. For a direct justification of the integral replacement, divide each log coordinate at mesh $10^{-20}$ and apply the result separately to each box, symmetrizing the slot indicators. This takes fewer than $10^{62}$ boxes with at most eight cuts individually. The ideal scores and their squares vary by less than $100\cdot10^{-20}$ in a box. The unordered mass at length $r$ is at most $\log(1/\eta)^{r-1}/(r-1)!$ at total one, by inserting $\sum x_i=1$ into the reciprocal product. The total change from $\xi-1\le .000001/k$, including the density, the lower-endpoint strips and the denominator $\overline{1/\xi}$, is below $10^{-40}$ using $\eta^{-4}$ and varying the last coordinate. The verifier allows $10^{-8}$ for these approximations in each moment. Removing $v\le\eta$ from the ideal first and second moments costs less than $50\eta$. Indeed $w_j\le v/R$ and for the triple $c\ge1/3$ and $b\ge R-v$ wherever the score is positive.

The ideal two-factor moments are
\[
 \frac{-\log(1-R)}R+\log\frac{1-R}R,\qquad
 \frac{-\log(1-R)-R}{R^2}+\log\frac{1-R}R .
\]
For triples integrate $w_3^j/(v b c)$ over the sorted domain for $j=1,2$. Given $c$, put $s=1-c$, $\ell=(1-2c)_+$ and integrate first in $v\in[\ell,s/2]$. When $1/3\le c\le R$ this gives
\[
 \left(\frac{1-2R}{R}\right)^j\frac{\log(c/(1-2c))}{c(1-c)} .
\]
For $R<c<1-R$, let $h'=s-R$ and $D=\log(\min(c,s)/R)$. Split at $v=h'$. The result is
\[
 \frac{1}{cR^j}\left(
 \begin{cases}
 D & j=1,\\
 sD-(\min(c,s)-R)&j=2
 \end{cases}
 +\frac{(h')^j}{s}\log(R/h')\right).
\]
Beyond $1-R$ the integrand vanishes. The rational checker uses monotone endpoint bounds on the separate factors on 4096 subintervals in each of the three ranges cut by $R,1/2$. The function $x^j\log(R/x)$ increases from zero through $1-2R$. Logarithms use the first 21 odd terms of the inverse hyperbolic tangent series after reduction to $[1,2]$ with explicit integer rounding and a geometric tail.

## 4. Joint restrictions on the group offsets

Multiplying $h=Z-I$ at the two labels and using (1) gives, simultaneously at every offset,
\[
 W_r(h,h)=X_r+a^2-2a+e_r,\qquad |e_r|<4\epsilon .             \tag{2}
\]
The factor $1-1/K$ on the nonprime terms at $r=0$ costs less than $10^{-100}$. The increment, including the error, lies in $[.23143,.23145]$. This identity is why a bound on $W_r(h,h)$ near its threshold would already amount to a prime estimate of comparable precision.

Suppose there is no separated pair. At each $n$ all prime counts then fit in three consecutive groups of the eleven-cycle, with the triple allowed to vary. Use
\[
 \lambda=11/T,\quad w=H/T,\quad z=\lambda w,\quad
 j=11\langle\sum_g C_g^2\rangle/T^2=X_0+z,\quad
 Y_C=11\langle(\sum_g C_g)^2\rangle/T^2 .
\]
[Projection](../../direct/projection/README.md) gives $Y_C\ge3(11.851648)z$ and $j\ge Y_C/3$. This uses its estimate *before* dropping dispersion of the three counts. [Coupled](../../direct/Coupled.md) gives $X_0\le4.130053$. Use the common bounds $35.0834257<T<35.0834264$, $.99999\le w,m\le1.00001$. In particular $X_0>3.40237$.

For a padded triple $(b_0,b_1,b_2)$ set $b=\sum b_i$ and $d'=b_1-b/3$. One has $(3/2)(d')^2\le\sum b_i^2-b^2/3$ and $b_1(b-b_1)=2b^2/9+bd'/3-(d')^2$. Thus with $e=j-Y_C/3$,
\[
 X_1\ge 2Y_C/9-\sqrt{2Y_C e/3}/3-2e/3,\quad
 X_1\le Y_C/4,\quad X_1+X_2=(Y_C-j)/2 .
\]
For the first lower bound use the smallest allowed $Y_C$ and largest $j$ throughout. Indeed $Y_C(j-Y_C/3)$ decreases for $Y_C>3j/2$, as here. Combining with (2) gives the following necessary conditions.

| Offset $r$ | Prime pairs $X_r$ | Signed composite pairs $W_r(h,h)$ |
|---|---:|---:|
| 0 | $(3.40237,4.130054)$ | $(3.6338,4.36151)$ |
| 1 or −1 | $>1.2169$ | $>1.4483$ |
| 2 or −2 | $>.5651$ | $>.7965$ |
| Sum for 1 and 2 | $>3.3520$ | $>3.8148$ |
| Each of 3 through 8 | zero | $[.23143,.23145]$ |

In particular $W_0(h,h)/(M_h/T)^2>2.9508$. This denominator is positive by §3. All pair bounds concern the original weights, with no division by $m$.

### Shared full-profile budget

There is a simultaneous restriction without an 11-by-11 matrix of unknown composite pairs. For each label put its eligible composite value in the class $s$ of its $h$ rounded toward zero to a multiple $q_s$ of $10^{-15}$. One can refine these classes with any other common factor data. Omit ineligible labels and primes. Define
\[
 p_s=M_{1_s}/T,\quad R_{r,s}=W_r(I,1_s),\qquad
 \bar R_s=\tfrac1{11}\sum_{r=0}^{10}R_{r,s}.
\]
A zero-mass class is omitted from every sum. The same $p_s$ is used for every offset. The aggregate $R_{r,s}$ has a prime anchor and a full partner, indexed at the same integer. It retains both label scales and the distinct-label restriction. From (1),
\[
 \left|\sum_s q_s R_{r,s}-(a-X_r)\right|<2\epsilon,\qquad
 \sum_s p_s q_s^2\le M_{h^2}/T.
\]
The rounding costs below $2\cdot10^{-7}$ since $\sum_sR_{r,s}<2\cdot10^8$ by the same prime-anchor calculation with just survival at $j$.

Set $\beta_0=1,\ \beta_{\pm1}=.40,\ \beta_{\pm2}=.18$ and all six far coefficients $-.36$. They sum to zero. For any supported triple,
\[
 \sum_{g,r}\beta_r C_g C_{g+r}\ge \tfrac{43}{79}(\sum_g C_g)^2 .
\]
For a fixed sum the minimum occurs at equal endpoints, since their squared difference has positive coefficient. Minimization over the middle coordinate then gives $(1+.18-2(.40)^2)/(3+.18-4(.40))=43/79$. The same cyclic quadratic form is nonnegative on arbitrary vectors. Remove the mean and write $U$ for the average of the forward and backward one-step shifts. The remaining operator is $.28+1.52U+2.16U^2$, positive by completing the square.

Consequently $\sum_r\beta_r X_r\ge43Y_C/79-z$. Equation (2) gives $\sum_r\beta_r W_r(h,h)>5.7541$. For the profile version apply Cauchy to $(q_s\sqrt{p_s}\beta_r)$ and $((R_{r,s}-\bar R_s)/\sqrt{p_s})$. The test against the constant $a$ vanishes. The arithmetic gives
\[
 \sum_{r,s}\frac{(R_{r,s}-\bar R_s)^2}{p_s}
 \ \ge\
 \frac{(43Y_C/79-z-2\epsilon\sum|\beta_r|)^2}
 {(M_{h^2}/T)\sum_r\beta_r^2}
 >13.79 .                                                   \tag{3}
\]
Using one far offset $r$ at a time also gives $\sum_s(R_{0,s}-R_{r,s})^2/p_s>10.43$ from $(X_0-4\epsilon)^2/(M_{h^2}/T)$. These full-profile budgets use centered divisor products through $.474$ beyond the fixed 150 marks. They are lower bounds required by confinement. An upper bound excluding (3) remains to be proved.

## 5. Restriction to four or more factors

Here the score $f=h-u$ is identically zero at primes, semiprimes and products of three primes. The mixed pair now has a one-sided constraint. The ideal two short lengths in §3 are nonnegative. The errors on those actual lengths are at most $2\epsilon$ and $6\epsilon$. For each length count multiply the unrestricted mass ceiling of 19 or 181 by 4.22 to upper-bound the cost against a prime on the other label. This uses the [partner square](../../credit/Square.md) on the prime and the full unweighted product at the opposite label, as in [Coupled §4](../../direct/Coupled.md). At the present lower cut $Y$ both parts in the character estimate are still at least $Y$ and [Short (2)](../../bias/Short.md) explicitly allows it. All short row coordinates on these labels are erased by roughness. Thus
\[
 W_0(I,f)\le a-X_0+\epsilon[2+4.22(2\cdot19+6\cdot181)]<-1.2878.     \tag{4}
\]
The two units of padding include (1) and the tiny transfer allowances in the square bound. The sign requirement in (4) comes from discarding the two nonnegative ideal scores.

For a test involving only composites, use the inner product
$(D,E)=(11/T^2)\langle\sum_g D_g E_g\rangle$ of group totals. Use $C,Z,f$ also for those totals and write $B_0$ for the constant vector $T/11$. Put $\mu=M_f/T$, $\nu=M_{f^2}/T$ and $Q=Z-aB_0$. Then
\[
\begin{array}{lll}
 (B_0,B_0)=m,&(B_0,C)=w,&(B_0,f)=\mu,\\
 (C,C)=X_0+z,&(C,f)=W_0(I,f),&(f,f)=W_0(f,f)+\lambda\nu .
\end{array}
\]
In the last two entries involving $f$ there is no prime-composite diagonal. The diagonal of $f$ with itself is retained. Also
\[
 (Q,Q)\le a\lambda+.00001,\qquad
 (Q,f+\theta C-b B_0)\ge \lambda\nu+\theta z-.0002             \tag{5}
\]
at $\theta=.344$, $b=-.096$. For clarity, the bounds here need the sharper $|m-1|<10^{-7}$. This follows by the no-block argument of Mask §2 at zero selected labels, using its (2) with $b=0$ and the negligible rounding cost. One has $|H/T-1|<10^{-6}$ by (1). Now $(Q,B_0)$ is bounded in absolute value by $2\epsilon$, $(Q,C)$ equals $z$ within $4\epsilon$, and $(Q,Q)$ has its stated upper bound by the first three lines of (1). For $(Q,f)$ expand $f=Z-I-u$ and use all of (1). The off-diagonal part of $(Z,f)$ is $a M_f/T$ within $2\cdot10^{-5}$ and its diagonal is $\lambda\nu$ because $Z f=f^2$. These give (5).

Expand the nonnegative norm $\|f+\theta C-bB_0-gQ\|^2$. This gives
\[
\begin{aligned}
 W_0(f,f)\ge{}&
 -2\theta W_0(I,f)-\theta^2(X_0+z)
 +2b(\mu+\theta w)-b^2m-\lambda\nu\\
 &+2g(Q,f+\theta C-bB_0)-g^2(Q,Q).
\end{aligned}
\]
Use (4) before replacing $X_0$ by its lower bound, since $2\theta-\theta^2>0$. For $g=0$, without the last line of (1), one gets $W_0(f,f)>.3768$. For $g=.28$ one obtains
\[
 W_0(f,f)>.4282,\qquad
 W_0(f,f)/(M_f/T)^2>2.192 .
\]
The denominator here is the square of a **negative** signed mean. The comparison to a product of means gives a scale only.

## 6. What the sign costs

From §3, even the marginal price $4.22 M_{h_-}/H$ for the negative part exceeds 1.84. This exceeds the size of the negative contribution needed in (4). A calculation using a single absolute comparison also loses information. For any $G\ge0$ positive where $h\ne0$, AM–GM permits the positive bound
\[
 2h_i h_j\le(h_i^2/G_i)G_j+G_i(h_j^2/G_j)
\]
with $0/0=0$. Even granting multiplication of the exact individual marginals divided by $m$ as a hypothetical pricing rule, the cost for $W_0$ exceeds 3.948. Indeed each label contributes at least $(1-\epsilon)d\cdot1.9872$ in absolute mass by §3. Apply Cauchy at each label, then AM–GM on the two orientations of each pair, retaining the fraction $1-11/k$ of distinct ordered pairs. This price is above 3.6338. The argument does not bound the true signed pair sum from below. Treating the two signs separately, exploiting cancellations, or working only with $f$ avoids that particular obstruction.

The exact arithmetic also uses a lower bound on the ratio of the filtered quadratic form to the squared Euclidean norm of the chosen coefficients in (3). It uses no sampled or independently redrawn factorizations. An initial arithmetic check of positivity imposed twice the required discriminant penalty. The corrected test is $4(.18+.36)(1-2(.18)-.36)>(.40+.36)^2$, equivalently $4(2.16)(.28)>1.52^2$.

## Verification

From the extracted research directory run the rational checker in the pinned non-root worker.

    bash g41/wide.sh - <g41/joint/profiles/check.py | cmp - g41/joint/profiles/checked.txt

The [record](checked.txt) verifies the numeric enclosures. The arithmetic script does not verify the analytic transfer or prove any of the remaining opposite bounds in §§4–5.
