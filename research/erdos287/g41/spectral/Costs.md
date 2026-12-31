# How far the determinant estimate goes

This is a paper argument from specified spectral inputs, for a separated sum. The [small count](Count.md) and the [two trace calculations](Transfer.md) address the exceptional part. The following details matter before assigning a level to any marked coefficient. The [exponent check](ledger.py) checks only the linear implications.

## Domain

Use the [G39 reductions](../../g39/Preparation.md), including the size guards in [Spectral](../../g39/Spectral.md). The sample enters here only through those guards, the same roots, and the same coefficient hypotheses. Retain the one inner bin. The two types of terms have the following sufficient length conditions. Lengths are logarithms in base $x$ after all slot rounding and insertion of the short divisor.

* The smooth sum has $0\le\theta\le.025,\ r\le.185001,\ s\le.406,\ r+s\le.57452,\ m\ge.465$, with the same large block and frequency conditions as G39. If a frequency survives then $m\le r+s+\theta+.000001<.611$. Use [Smooth](../../g39/Smooth.md) without the new trace argument. Here $2\theta+s-m\le-.009$ for the zero determinant, replacing the earlier $-.020$ estimate. Also $h_*-r\le-.034$. See [correction 2](../Review.md#corrections-and-conventions) for a second calculation. In the test of the dual length replace .01 by .008, which still permits precisely the same truncation. The earlier development check asking for .01 failed. In particular the minimum possible $2r+s+m-1$ under $r+s+\theta\ge.49999999995$ and $s\le.406$ is at least .00899999990. A critical reading caught the need to allow .185001 after rounding.
* In Type II use $s,d,f$ in the order of [Columns](../../g39/Columns.md). Write

```math
\xi=s+d+f,\quad \beta=\nu-\theta+d+f,\quad
 H_0=\xi+\beta+2\theta-1,\quad K_0=\beta-\xi .
```

Assume

```math
0\le\theta\le.025,\quad .05\le\nu\le1/3,\quad
 s+\theta\le\nu-.000001,\quad \xi+\theta\ge.49999999995,
```

```math
d\le.342,\qquad \beta\le.57452,\qquad
 2\beta-d\le.89982,\quad 2\beta+3d\le1.89982.                   \tag{8}
```

There is no individual .38 upper limit on the last bin. Take $H_0\ge-.000001$ when applying the nonzero frequency analysis. Here $\xi+\theta<.600$, and $SR/M<x^{-.06}$ with the local G39 notation. Thus the earlier complete-square comparison and the return to (14) apply. In particular no change to the average at small conductors or to auxiliary root coefficients is used to obtain the saving.

## Cutoffs and twists

In (12)–(14) of [OffDiagonal](../../g39/OffDiagonal.md) replace the sharp first frequency cut by bounded overlapping smooth windows before the second Cauchy inequality. For instance take a nonincreasing smooth step $\psi$, one below 1 and zero above $4/3$, by integrating a translated and rescaled copy of the density of [Peng, Lemma A.1](https://hexagonmath.org/pdf/2612.00039v1#page=25). The density is the convolution of 16 uniforms. Fourteen continuous derivatives suffice throughout. Use differences $\psi(v/(3/2))-\psi(v)$ at the scales $(3/2)^j,\ j\ge0$, and the residual $\psi(v)$ for the integer 1 alone, tapering it to zero below $1/2$ without changing the integer samples. Each other window is supported on $[1,2]$ after scaling. Keep all windows through the earlier guard, so the tail estimate without derivatives on the partition still suffices. Apply the same partition to the signed absolute determinant index after removing zero. A singleton at 1 is in the first closed spectral block. Use full output frequency blocks in the mixed trace. No discontinuity in the two frequency variables in (4) may be introduced there. Any needed approximations of finitely differentiable cutoffs in the trace identities follow by smooth convolution in the log variable, with bounded derivatives up to order 12 and the transform majorants below. The signs and the uniformity of the main column are as in [Transfer](Transfer.md).

The first Fourier separation, before forming the square (14), now uses four derivatives of the log cutoff, with the same fixed transition construction. Write $u$ for its Fourier variable. Differentiating the Fourier integral of the physical cutoff at most four times costs at most a fixed constant times $(1+\log x)x^{8\cdot10^{-14}}$ on the enlarged range of [Spectral](../../g39/Spectral.md). Hence the absolute density is at most

```math
x^{10^{-12}}(1+|u|)^{-4}.
```

One can work separately at each $u$, taking the square root in (14) before integrating. In particular the two copies of the first Fourier parameter can be taken equal.

Use the first trace as in [Peng (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26), with the scaling matrix of [Pascadi (3.9), Lemma B](https://arxiv.org/pdf/2404.04239v2#page=13). In Fourier inversion of its mixed test apply two derivatives in the log of the ordinary dual index and **four** in the log of the determinant index. Along with the six transform derivatives these use at most 12 derivatives. In the argument just before the spectral Cauchy inequality on page 26 one therefore integrates the Fourier cutoff by parts at most $12+2$ times. Its order is $10^{20}$. This gives the same factor $\min(1,(P_0/P)^2)$, with decay

```math
(1+|w|)^{-2}(1+|v|)^{-4}
```

in those two log parameters respectively. The norm in Lemma A.2 on the first column is uniform in $w$. The extra derivative constants here, and for the transitions and the next Poisson step, can all be bounded by $e^{10^8}$. For example a derivative of order $i\le 14$ of the uniform convolution density has sup norm at most $100^{i+1}$ by taking differences in $i$ of the convolutions. Even the bounds $(16(10^{20}+1))^{14}$ for the physical cutoff and $10^{2000}$ for fixed products, derivatives and changes of scale fit this allowance. We use the regular spectrum estimates and transform bounds of that appendix, (20) and Lemma A.2 as inputs. The additional power in the exceptional estimate comes from (5), not from the statement of (22).

To make the Fourier guard in (5) precise, let $L_0=1+|u|+|v|$. Use $D_j=10^6 2^j L_0$, $j\ge0$, in (1)–(2). Count the inner box once and then differences of successive boxes. In the four real variables used in [Transfer](Transfer.md) the amplitudes have derivatives of order $i\le8$ bounded by $e^{10^8} L_0^i$. Indeed $a'/a$ is bounded and the signed log arguments in their windows are bounded away from zero. The determinant divided by its window scale is a bounded nonzero constant times the new transverse coordinate on the support. The log of the coupled trace test is a constant plus half the two log arguments. On a noninitial annulus at least one scaled frequency is $\ge 2^j L_0$, by the formula for the difference frequency and then the triangle inequality for the other representative. Eight integrations in that coordinate give $e^{10^8}2^{-8j}J^4/R^2$. All four integrations are ordinary Poisson summation on a compactly supported function, with absolutely summable transforms after this bound.

For $t_0=k^{-1.2}$, the elementary small-prime split in Spectral gives
$\mathcal D\le x^{10^{-25}}D_j^{2t_0}$ since the integers in (2) are at most $x^{10k}D_j^2$. Thus after summing $2^{-8j}D_j^{4+8t_0}$ and taking the spectral square root the additional growth is at most a constant times $L_0^{2+4t_0}$. Both parameter integrals converge, since $2+4t_0<2.1$, even if this whole charge is taken for each separately. Treating the twist derivatives as uniformly bounded without this payment would leave a gap.

## Payment in powers of the main variable

In (8), $d\ge2\beta-.89982$ gives

```math
d-2K_0\ge2\xi-.89982>.05017,\quad
 d-H_0-K_0\ge1-2\theta-.89982\ge.05018,\quad
 d-K_0-\theta\ge\beta+\xi-\theta-.89982>.02517.
```

These imply (7)'s first two conditions and $4QF|\alpha|<AB$ even at $B=1$. They also ensure $T<U$ with room. Take $Y_2$ as in Transfer, using the ordinary bound (20) if the extra factor is one. Together with the choice $Y_1=U^{2-1/16}/P$, the two column bounds give at most the ordinary price times the larger of 1 and the exceptional factor displayed at the end of Transfer. In particular $Y_2$ need not be uniform over different windows, but is fixed on each application. The original mixed trace has argument parameter at least $x^{.49}$ and log size below $3\log x$. The ordinary dual length has exponent $d$, within the $375/512$ test at level exponent $2d$.

With full lengths the exponents to pay before taking the root in (14) are

```math
\begin{split}
 E_0 &= 2\beta-d+4\theta-1,\\
 E &= 2\theta+3d/2+(\xi+\beta)/2-1,\qquad
 E_a=E+(7/64)(2\beta+2\theta-31d/8),\\
 E_g &= E_a+(H_0-d)/2,\qquad
 E_b=E_a+(7/32)(K_0+\theta-H_0).
\end{split}
```

They correspond to the zero determinant, ordinary term, old exceptional term, large common divisor and new exceptional term. Only $E_0,E,E_g,E_b$ must be negative. The old Ramanujan term is smaller than the ordinary one. With window exponents $\lambda=\log_x F,\ j=\log_x J$, replace $E$ by $E+(\lambda-K_0)/2+j-H_0$ and $K_0,H_0$ in the last two corrections by $\lambda,j$. This only lowers the three nonzero prices for smaller windows. The upper envelope used for $E_b$ is still valid if $J<FQ$.

In (8) we have $E_0\le-.00018$, and $E,E_g,E_b$ are at most $-.0000905,-.0006232265625,-.0130835390625$ respectively. For the last three substitute $\xi\le\beta-.000001,\ d\le(1.89982-2\beta)/3$ and then maximize at $\theta=.025,\ \beta=.57452$. At these simultaneous endpoints $d=.25026$ the old $E_a$ reaches $+.0249872734375$. This is a difference in sufficient bounds on a domain. No existence of a prime sum realizing a worst-case exponent is asserted.

The constants and divisor factors fit the G39 power convention above, with the explicit enlargement of the first frequency by $2x^{10^{-14}}$ and second by $100x^{10^{-15}}$. The counts of additional windows, including $g,F,J,B$, and the constants in the two Fourier integrals need fewer than $10^6$ fixed, logarithmic or divisor factors as in Spectral. Even charging 1000 factors of $x^{10^{-12}}$ after the integrations costs below $10^{-8}$ in (14). Thus the second square has a relative power saving exceeding .00008 before taking its root. This establishes the proposed new separated estimate from the cited inputs. Assignment of all required slots and payment of their prices are separate tasks.

## Checks

Run `bash g41/verify.sh --quick` from the collection root.

The [recorded implications](exponents.txt) include a deliberate negative control. The check named geometry tests the more stringent inequalities on the portion where the old exceptional price is too high. The weaker sufficient inequalities given above hold everywhere. The [finite comparison](tuples.txt) checks the use of the common rotation and the residue count. Neither program proves a trace identity.
