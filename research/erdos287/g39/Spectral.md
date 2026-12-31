# Complete sums and costs of separation

Here are the precise input and losses used in [Smooth](Smooth.md) and [OffDiagonal](OffDiagonal.md). This note includes the signed-block calculation of the earlier investigation so its application can be checked without importing its conclusion.

## Conventions for small factors

Use $v=\log x,\ E_a=\exp(v^a)$, [Preparation](Preparation.md). At the stated cutoff the following inequalities are convenient.

* For $1\le n\le x^{10k}$, $\tau_2(n)^{10^{22}}\le x^{10^{-30}}$. Indeed take $t=k^{-1.2}$. Primes $p\ge 2^{1/t}$ satisfy $j+1\le p^{jt}$. Each smaller prime costs at most $(1-2^{-t})^{-2}$ times this power, by summing the geometric derivative. Take logs and use $10^{23}k^{-.2}<10^{-40}$ and the comparisons of [Characters](Characters.md).
* Any $10^{25}$ factors between $E_{.6}^{-1}$ and $E_{.6}$ change a log length divided by $v$ by less than $10^{-25}$ in total. This includes all fixed data, rescalings, angular cutoffs, dyadic constants, $10^{10^{25}}$ and the divisor-count truncations. Here and below this power convention is used only against actual powers of $x$. When comparing two smaller exponentials, the indicated indices of the losses must be paid before taking any power bound.
* We use $x^{10^{-14}}$ times the **ideal** dual length for each of the two initial Poisson expansions, taking a full last dyadic interval if convenient. If even 1 is outside the cutoff, the full nonzero part is in the tail. Changes through $E_{.6}$ in the actual dual length are harmless. An exponent guard of $-10^{-6}$ on that ideal length therefore suffices. A continuous scale below 1 can be used when it still supports a nonzero frequency after this enlargement.

For clarity, in these expansions let $L$ be the physical length of the variable and $l$ the modulus. Its class $b$ contributes terms

```math
(L/l)\widehat g(h L/l)e(hb/l),\qquad
          \widehat g(t)=\int g(y)e(-ty)\,dy .
```

The smooth functions used below have support in $[1/3,6]$, absolute value at most $10(1+v)$, and integral of the absolute derivative of order $r=10^{20}$ at most $E_{.12}$. For a tail $|h|>x^{10^{-14}}H$ with $l/L\le E_{.6} H$, integrating by parts $r$ times, reserving two powers for $\sum h^{-2}$, costs less than $x^{-10^5}$ per tuple. Here $l,L,l/L,L/l\le x^4$, and $10^{-14}(r-2)>9\cdot10^5$. All sums at either application involve fewer than 30 integer indices each below $x^5$ once the convolution, labels and slots have been combined. Their absolute coefficients apart from lengths cost at most $E_{.6}$ or the divisor powers above. Thus a total $x^{-100}$ is sufficient for these tails.

On one surviving signed dyadic range split the remaining transform by Fourier inversion in $\log |h L/l|$. Translate this variable to center its range at zero. Each length in the ratio is fixed or dyadic, at most twelve factors or reciprocal factors, so the translated variable lies in $[-10,10]$. Multiply by a function equal to 1 there and zero off $[-11,11]$, with two bounded derivatives, for example transitions by the quintic $1-10u^3+15u^4-6u^5$ for $0\le u\le1$. On this enlarged range $|h L/l|\le x^{2\cdot10^{-14}}$. The $L^1$ norms in the log variable of the product and its second derivative are at most $10^{12}(1+v)x^{4\cdot10^{-14}}$, by differentiating the original Fourier integral twice. Two integrations by parts give an integrated absolute Fourier cost below $x^{10^{-12}}$. Each Fourier mode separates into factors of absolute value one, one on each variable. This is done **before** the relevant Cauchy inequality, so that all later extensions see only those phases. Fixed divisibility and coprimality restrictions are dealt with separately.

## Spectral input

For a coefficient $B_{u,v',w}$ on positive $u,v'$, signed nonzero $w$, majorize the squared norm of

```math
\sum_{u,v',w} B_{u,v',w}
 \sum_{c,z\ge1,\ (uz,v'c)=1}
       \phi(c/C)\phi(z/D') e\!\left(\frac{w\overline{u z}}{v'c}\right).
```

Any fixed rotations have modulus one. The coefficient may not depend on $c,z$.
Use the theorem [physical_signed_classical_square](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/ClassicalSource.lean#L84), in the public proof of Peng's 145-group result. Pinned commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, blob aedb1eab1e32dabc331aa834c7870bc74d3e843e. This is the signed frequency theorem before the last summation. The later [physical_classical_bound_M0](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/Closed.lean) has a lower bound on $x$ that fails at our assigned example. We cannot use that theorem there. The earlier statement has **no** such hypothesis. We use it as an external theorem, with a paper translation of the variables. The public project was not rebuilt here. [G38Lengths](../g38/lean/G38Lengths.lean) checks the length and exponent arithmetic only.

Write the five complete-sum lengths as $U,V',T,C,D'$. They are local to this argument. After the first squaring steps, as in [Peng pp. 13 and 26](https://hexagonmath.org/pdf/2612.00039v1#page=13), the sum has arbitrary complex coefficients $B_{u,v,w}$ and phase
$e(w\overline{u z}/(v c))$, restricted by $(uz,vc)=1$. We use the product cutoff $\phi(c/C)\phi(z/D')$ of [DICutoff](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/DICutoff.lean) at order $10^{20}$, between zero and one, equal to one on $[1,4]$ and supported in $[1/2,5]$. Insert this majorant in the nonnegative square before opening it. Split the two free ranges first if needed, using Cauchy with a constant number of factors for bounded length ratios, or the already allowed logarithmic number for dyadic ranges. Coefficients outside the actual support are zero. Keep any factor that varies with $c,z$ separated or removed in the preceding Cauchy step, as detailed below.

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

See the definitions of [the constant](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/Threshold/Basic.lean), [the power](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/IntervalMean/Constants.lean) and [the two terms](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/Gain.lean). The divisor assumption follows from the divisor bound above. At $v_x=\log x\ge2^{8000Jk^2}$, $2^{10^{24}}\log2<10^{-18}v_x$. The constant thus costs less than $x^{10^{-18}}$, regardless of Peng's final threshold.

At $h=0$, use the Ramanujan bound $(w,v)(w,c)$. The sum over $c$ of $(w,c)/c$ on the support is at most $20\tau(|w|)$, by expanding divisors. In Cauchy the remaining sum over $v,w$ is bounded via $(w,v)^2\le\sum_{r\mid(w,v)}r^2$, $\tau(rn)\le\tau(r)\tau(n)$, and $\sum_{n\le y}\tau(n)^2\le y(1+\log y)^3$. After division by $(V')^2$ this costs at most $100 T(1+\log(4V'))^3(1+\log(2T))^3$. Thus the third squared length term is $D'^2TU$, up to constants and logarithms. Its omission would not be justified.

Consequently, with $\mathcal L,Y_0<x^3$, the squared complete sum is at most

```math
x^{10^{-12}}\big(CD'U^2(V')^2+C^2D'U(V')^{3/2}+D'^2TU\big)\|B\|_2^2. \tag{S}
```

For example $5\cdot10^{-15}\log_x\mathcal L\le15\cdot10^{-15}$, and all window counts, factors from summing signs, logarithms and numerical constants above cost less than $10^{20}(1+v_x)^{20}<x^{10^{-15}}$. This includes splitting $|w|$ into windows and padding a final partial one with zero coefficients. This step does not invoke a spectral estimate with an unspecified implied constant.

Use dyadic coefficient windows, padding with zero at any extraneous integers. For example, start at 2 when all first indices are at least 2 and split with half-open intervals before padding. For the third variable use the actual windows through the stated upper length, even if that upper bound differs from the size of some entries. Decreasing this length weakens neither of the two upper restrictions on it and only increases the lower bound for the spectral argument. The upper bound on that argument follows from ignoring the denominator except for an absolute constant. The three powers of length in (S) increase with the third length or are independent of it.
