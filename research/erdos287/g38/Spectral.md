# A second spectral calculation at the prescribed cap

There is a way to avoid [Peng v1 (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26) in the proposed proof of (D38). The ordinary bound in [Peng (18)](https://hexagonmath.org/pdf/2612.00039v1#page=21) looks too costly on the whole parameter region in G23. The smaller region actually used here fits, even in the shared Type II calculation. The closest exponent is below $-.0001005$. This is a separate calculation of the spectral step of the **same** dispersion proof. All steps before the complete sums still have to hold. In particular this section is not an independent derivation of (D38) from a theorem on primes in ordinary progressions.

## Which input and which threshold

Use the theorem [physical_signed_classical_square](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/ClassicalSource.lean#L84), in the public proof of Peng's 145-group result. Pinned commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, blob aedb1eab1e32dabc331aa834c7870bc74d3e843e. This is the signed frequency theorem before the last summation. The later [physical_classical_bound_M0](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/Closed.lean) has a lower bound on $x$ that fails at our assigned example. We cannot use that theorem there. The earlier statement has **no** such hypothesis. We use it as an external theorem, with a paper translation of the variables. The public project was not rebuilt here. [G38Lengths](lean/G38Lengths.lean) checks the length and exponent arithmetic only.

Write the five complete-sum lengths as $U,V',T,C,D'$. They are local to this argument. After the first squaring steps, as in [Peng pp. 13 and 26](https://hexagonmath.org/pdf/2612.00039v1#page=13), the sum has arbitrary complex coefficients $B_{u,v,w}$ and phase
$e(w\overline{u z}/(v c))$, restricted by $(uz,vc)=1$. We use the product cutoff $\phi(c/C)\phi(z/D')$ of [DICutoff](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/DICutoff.lean) at order $10^{20}$, between zero and one, equal to one on $[1,4]$ and supported in $[1/2,5]$. Insert this majorant in the nonnegative square before opening it. Split the two free ranges first if needed, using Cauchy with a constant number of factors for bounded length ratios, or the already allowed logarithmic number for dyadic ranges. Coefficients outside the actual support are zero. Keep any factor that varies with $c,z$ separated or removed in the preceding Cauchy step, as required in [Analysis](Analysis.md).

## Payment without the final threshold

For $w\ne0$, complete in the free variable $z$ by Poisson summation. In a signed dyadic $w$ range, the summand at Poisson frequency $h$ contains

```math
\phi(c/C)\frac{D'}{vc}\widehat\phi(hD'/(vc))\,
 S(h,w\bar u;vc)
```

when $(u,vc)=1$. This is the [mixed frequency](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/RootDistributionReduction/ModerateTypeI/FirstMellin/SecondPoisson/Mixed.lean). The [finite reindexing](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/RootDistributionReduction/ModerateTypeI/FirstMellin/SecondPoisson/FixedDictionary/Finite.lean) and [joint dictionary](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/RootDistributionReduction/GammaDispersion/PrimitiveDI/WellFactorable/NativeJointDictionary.lean) identify the two signed windows after summation. The $u,v,|w|$ windows of the external theorem include both endpoints. Prime moduli are not required. One can zero-pad coefficients on their endpoints. The singleton $v=1$ is included at $V'=1$.

Let $\mathcal L=UV'$, $P_0=V'C/D'$. Cut the Poisson sum only after whole windows $[1,2],[2.5,5],[5.5,11],\ldots$, through the first endpoint at least $100x^{10^{-15}}\max(1,P_0)$. They are closed windows with no duplicate integers. Their right endpoints are $3\cdot 2^i-1$, as in the [rounded windows](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/RootDistributionReduction/ModerateTypeI/FirstMellin/SecondPoisson/RoundedWindow.lean). For the tail, $r=10^{20}$ integrations by parts and the derivative bound $(16(r+1))^r$ give a bound $5(16(r+1)vc/(2\pi|h|D'))^r$ on the transform. Summing the power tail, using $vc\le 10V'C$, the trivial complete-sum bound $vc$, all lengths below $x^3$ and Cauchy on $B$ costs less than $x^{-100}\|B\|_2$. Indeed $10^{-15}(r-1)>99000$, and the fixed derivative constant has logarithm below $10^{24}$. No arbitrary truncation inside a Poisson window is required.

For one nonzero signed window $|h|\sim P,\ |w|\sim T$, set

```math
Y_0=\frac{V'C\sqrt U}{2\pi\sqrt{PT}},\quad
 F_0=x^{10^{-18}},\quad C_{\rm sp}=2^{2^{10^{24}}}.
```

Under $U>1,\ V'\ge1,\ C,D'>0,\ P\ge1,\ T>0,\ P,T\le\mathcal L,\ Y_0\ge100 e^6$ and $\tau(l)\le F_0$ for $\mathcal L\le l\le4\mathcal L$, the signed theorem gives the following squared bound

```math
C_{\rm sp}F_0\mathcal L^{5\cdot10^{-15}}
 (1+\log(2Y_0))^2
 \big(CD'U^2(V')^2+C^2D'U(V')^{3/2}\big)\|B\|_2^2 .
```

See the definitions of [the constant](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/Threshold/Basic.lean), [the power](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/IntervalMean/Constants.lean) and [the two terms](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/Gain.lean). The divisor assumption follows from (D2) in Analysis. At $v_x=\log x\ge2^{8000Jk^2}$, $2^{10^{24}}\log2<10^{-18}v_x$. The constant thus costs less than $x^{10^{-18}}$, regardless of Peng's final threshold.

At $h=0$, use the Ramanujan bound $(w,v)(w,c)$. The sum over $c$ of $(w,c)/c$ on the support is at most $20\tau(|w|)$, by expanding divisors. In Cauchy the remaining sum over $v,w$ is bounded via $(w,v)^2\le\sum_{r\mid(w,v)}r^2$, $\tau(rn)\le\tau(r)\tau(n)$, and $\sum_{n\le y}\tau(n)^2\le y(1+\log y)^3$. After division by $(V')^2$ this costs at most $100 T(1+\log(4V'))^3(1+\log(2T))^3$. Thus the third squared length term is $D'^2TU$, up to constants and logarithms. Its omission would not be justified.

Consequently, with $\mathcal L,Y_0<x^3$, the squared complete sum is at most

```math
x^{10^{-12}}\big(CD'U^2(V')^2+C^2D'U(V')^{3/2}+D'^2TU\big)\|B\|_2^2. \tag{S}
```

For example $5\cdot10^{-15}\log_x\mathcal L\le15\cdot10^{-15}$, and all window counts, factors from summing signs, logarithms and numerical constants above cost less than $10^{20}(1+v_x)^{20}<x^{10^{-15}}$. This includes splitting $|w|$ into windows and padding a final partial one with zero coefficients. This step does not invoke a spectral estimate with an unspecified implied constant.
## Type I substitution

All subsequent lengths are exponents to base $x$. Use $\theta,\xi,r,s,m$ for the auxiliary modulus, main modulus, first and second bins, and long variable. Put $\xi=r+s$, $H=\theta+\xi-m$. For a surviving box

```math
.5-\theta-5\cdot10^{-11}\le\xi\le.553006,\quad
  r\le.185,\quad s\le.406,\quad .465\le m\le\theta+\xi.
```

The last inequality allows the tiny cutoff enlargement in [Peng p. 13](https://hexagonmath.org/pdf/2612.00039v1#page=13). A box with its ideal exponent just outside can be clipped at the endpoint for the calculation and charged the length change. In the order used above the ideal five exponents are

```math
(\theta,2r,r+H,s,1-m).
```

In fact the first variable is $B'F_iq$ with $B'$ the denominator of the main root. In particular it exceeds one even when $q=1$. Choose a window with $U>1$. The second variable incorporates the stripped common factors. Both the fixed and stripped factors are absorbed in the small length allowances. The last two free variables carry exactly the coprimality in the complete sum. In making the unrestricted square one has first frozen the two residue classes of the first modulus factor and the Poisson frequency modulo $F_i q$. Their equality tests after opening depend only on the coefficient variables.

Here $\log_x\mathcal L=\theta+2r,\ \log_x P_0=2r+s+m-1$. The latter exceeds .02 and is below the former by more than .04, while $r+H$ is smaller than the former by more than .05. The minimum spectral argument has exponent greater than .27 in the ideal lengths. The upper bound $Y_0<x^3$ has more than one unit of exponent to spare. Hence the conditions of (S) survive the cutoff enlargement.

For clarity, with $Q=x^\theta,R_1=x^r,S_1=x^s,M_1=x^m,H_1=x^H$, the first square prefactor times the norm is bounded by

```math
\frac{xQM_1}{R_1^2 S_1}\frac{R_1 H_1}{\sqrt Q}=xQ^{3/2}
```

up to the small losses of [Peng §5](https://hexagonmath.org/pdf/2612.00039v1#page=13). The condition $QH_1<R_1$ holds. If $H_1<Q$, the count of frequency classes saves $H_1/Q$ against the extra norm factor $(Q/H_1)^{1/2}$. Thus relative fourth powers cost the three terms of (S) times $Q^3/x^2$. Their respective ideal exponents are

```math
5\theta+4r+s-1-m<-.22,\quad
 4\theta+3r+2s-1-m<-.02,\quad
 5\theta+2r+s-3m<-.52 .
```

The determinant zero term has exponent $(3\theta+s-m)/2<-.0009$ in the relative error itself. All of these comparisons are in **firstLengths**.

## Shared Type II substitution

Use [the shared-modulus arrangement](../g22/adversarial/shared-distribution.md#the-first-square-and-the-common-class), not the original five lengths of Peng's Type II step. Below the letter $R_1$ denotes a modulus length. Use

```math
Q=x^\theta,\quad N_1=x^\nu,\quad M_1=x^{1-\nu},\quad
 A=x^d,\quad E=x^f,\quad R_1=AE,\quad S_1=Qx^s,\quad
 K=N_1/S_1,\quad H_1=R_1^2 S_1/M_1 .
```

Put $\xi=s+d+f,\ \beta=\nu-\theta+d+f,\ H=\log_x H_1$, $t_0=\nu-\theta-s+d+H$. At nonzero determinant the ideal exponents are

```math
(2d,0,t_0,\nu+d+f,\nu+f).
```

The actual first variable is $\Delta a a'$, where the intersection $\Delta$ was stripped from the two columns. The second is identically one. The third is $\mathfrak a t(ha'-h'a)$, with $t=(n_1-n_2)/(s_0q)\ne0$ and $\mathfrak a$ the rescaled main root numerator. The free variables are $c=n_1r_2,\ z=n_2 b_1$. The reduction in Analysis is essential for the coefficient to be independent of these two.

For the capacities of Analysis, **secondLengths** gives $H-d<-.038,\ t_0<2d-.038$. If any nonzero Poisson frequency occurs then $H\ge-.0001$ and $d>.037$. Thus $U>1$, $\log_x P_0=d$, $\log_x\mathcal L=2d$, and $T<\mathcal L$ with room. The minimum ideal spectral argument has exponent above .15 and the upper exponent below two. This verifies all length conditions of (S), also after the frequency and length perturbations. In particular there is no need for a spectral statement at $U=1$.

The outer factor in the relative second square [G22, (4)](../g22/adversarial/shared-distribution.md#the-shared-correction-and-the-second-square) times the coefficient norm is at most

```math
\frac{Q}{A R_1^2 N_1^2}\sqrt K\, A H_1
```

up to small losses. Inserting **square roots** of the three length terms of (S), the ideal exponents are respectively

```math
E_1=2\theta+\tfrac32d+\tfrac{\xi+\beta}{2}-1,\quad
 E_2=\tfrac52\theta+\tfrac12 d+\tfrac12\xi+\beta-1,\quad
 E_3=E_1+(t_0-3d)/2 .
```

The identities are in **paidTerms**. Here $E_1<-.04,\ E_3<E_1$. The tight term is $E_2$. Use the **actual** bounds

```math
d\le4(.553)/9+.000001,\quad \xi\le.553006,\quad
 \beta\le.553007.
```

They give $E_2<-.0001005$ including the allowance for the short factor. The zero determinant has separate exponent $2\beta-d+4\theta-1<-.0023$. In particular using .59031 in place of .553007 would invalidate this proof.

The additional factor from (S) contributes less than $10^{-12}$ in any of these exponents. Perturbations in fixed factors, cutoffs, the norm and Mellin separation use the powers in [G22](../g22/triple/distribution.md#size-of-the-discarded-factors) and [G23](../g23/weighted/distribution.md). Even $10^{-8}$ covers $10^4$ factors each of size $x^{10^{-12}}$. The remaining power saving exceeds $5\cdot10^{-11}$ after fourth roots. This replaces the spectral evaluation only. Reinstating the common density, exceptional terms and box errors is still necessary.
