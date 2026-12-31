# From one bound on smooth eigenfunctions to the same physical sum

This is a supplementary paper argument for [Spectral](../Spectral.md) and [Distribution](../marks/Distribution.md). The separate experiments with an external Lean project are outside this package. G41 explicitly assumes the named spectral inputs. See its [scope](../../g41/Review.md#limits-on-the-spectral-comparison).

## Common object

In this note $X=x^3$ is a bound on lengths. It is unrelated to the progression length named $X$ elsewhere. Use $V$ for the length called $V'$ in Spectral, $D$ for $D'$ and $T$ for a dyadic scale of $|w|$. Fix a sign for $w$ and an **arbitrary complex** table $B(u,v,w)$ independent of $c,z$. Sum over the **closed** windows $U\le u\le2U,\ V\le v\le2V,\ T\le |w|\le2T$. Write $E=\sum|B|^2$, $L=UV$, and $\phi$ for the cutoff of order $r=10^{20}$. The common sum is

```math
\mathcal A=\sum_{u,v,w}B(u,v,w)
 \sum_{\substack{c,z\ge1\\(uz,vc)=1}}
  \phi(c/C)\phi(z/D)\,e(w\,\overline{uz}/(vc)).
```

The inverse is modulo $vc$. Physical uses each integer $z$, which is equivalent by support. The sum over positive $c$ through $\lceil5C\rceil$ is also exact. At a unit $u$ modulo $l=vc$, the individual Fourier term of frequency $h$ in $z$ is

```math
\phi(c/C)\,(D/l)\,\widehat\phi(Dh/l)\,S(h,w\bar u;l).
```

At a nonunit $u$ it is zero. No coprimality between $v$ and $c$ is necessary. The modulus need not be prime. The transforms have the minus sign in the Fourier integral. The zero term uses $(|w|,v)(|w|,c)$ to bound the complete sum. The proved decay inequality may discard the factor $2\pi$ saved by integration by parts. The bound below already absorbs this loss.

For $1<U,\ 1\le V,D,C,T$, all at most $X$, and $0\le\epsilon\le1$, put $H=10X^\epsilon\max(1,VC/D)$. The nonzero windows have length parameters

```math
P_j=(3\cdot2^j-1)/2,\qquad 0\le j\le J=\lfloor\log_2\lfloor H\rfloor\rfloor .
```

These are $[1,2],[2.5,5],[5.5,11],\ldots$ with each integer included exactly once through the last endpoint. For each of the two signs of $h$ keep the whole window, even at the top. All $P_j$ lie between 1 and $3H$. Let $B_*(P)$ bound the norm of this signed block. Then Assemble gives

```math
\begin{split}
 \|\mathcal A\| \le{}&
 \sqrt{160000D^2 U(2T)(1+\log(2T))^3(1+\log(4V))^3 E}\\
 &+10^5(16(r+1))^r X^{6-\epsilon r}\sqrt E
 +2\sum_{j=0}^J B_*(P_j).
\end{split} \tag{1}
```

This uses the generic truncation and signed zero-frequency estimates. In particular, it includes the correction for $5C$ nonintegral. For $X=x^3,\ \epsilon=10^{-15}/3$ we have $3H\le100x^{10^{-15}}\max(1,VC/D)$, within the frequency range already paid for. The tail exponent in base $x$ is $18-10^5$. The logarithm of its constant is below $10^{24}$. At the stated large-$x$ cutoff the tail therefore costs **at most** $x^{-100}\sqrt E$. Indeed $10^{24}\le99882\log x$ there. This weak inequality also covers $E=0$, when every term vanishes. It supersedes the strict wording in the earlier account for that boundary case. This truncation can end earlier than the one in the original notes. We replace that cut **together with its tail estimate**. No bound for a partial window or for the difference between two sums is needed. No final threshold from the external project enters (1).

Take dyadic windows from 1 for integer variables, and from 2 or later for $u$. In Smooth $u=B'Fq>1$, and in OffDiagonal $u$ has the positive exponent $2d$ with the stated margin. For a length touching the integer 1 use scale 1. If the length is smaller than 1 and the dyadic range is nonempty this changes the scale by at most a factor of two. The two positive free lengths are at least one after this convention. The cutoff is chosen **before** opening the square. Use a separate Cauchy split for any change of physical window. Zero padding of $u,v,w$ is legitimate for the table. No zero padding in $h$ is assumed.

## Two substitutions

Set $Y=VC\sqrt U/(2\pi\sqrt{PT})$, and require $100e^6\le Y$ for $1\le P\le3H$. Let $F\ge1$ bound the number of divisors of every integer in $[L,4L]$. In both cases Complete applies the estimate directly to $\mathcal A$ with the same $E$.

1. **Ordinary signed bound.** If $T\le L$ and every such $P\le L$, one may take

```math
B_*(P)^2=2^{2^{10^{24}}}F L^{5\cdot10^{-15}}(1+\log(2Y))^2
 (CDU^2 V^2+C^2DUV\sqrt V)E .
```

SignedInput uses the [original square theorem](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/ClassicalDI/CorrectedBound/ClassicalSource.lean#L84). With $L,Y\le x^3,\ F=x^{10^{-18}}$, inequality (1) recovers (S) of [Spectral](../Spectral.md). Indeed $H\le10 x^{6+10^{-15}}$ and $J+1\le20\log x$. The exponent contributed by $L$ is at most $15\cdot10^{-15}$, the constant and $F$ each cost at most $10^{-18}$ and all remaining powers of $\log x$ and numerical constants together cost less than $10^{-15}$ after squaring. Here the exponents are measured to base $x$, with $\log x\ge2^{8000J_0 k^2}$ for the dimension parameter $J_0$ in Setup. The first term of (1) supplies the extra $D^2TU$ term in (S).

2. **Averaged bound.** If every such $P\le L^{375/512}$, the eigenvalue input below suffices for

```math
\begin{split}
 B_*(P)={}&e^{4200000}(1+\log(2Y))(1+\log(2L))
 \min\left(1,\left(\frac{2VC}{DP}\right)^2\right)
 DU\sqrt{VP}\\
 &\cdot\sqrt{(1+P/L)(1+T/L)}\sqrt E\sqrt F
 \max\left(1,\left(\frac{(C/(2\pi))^2 V}{L^{31/16}}\right)^{7/64}\right).
\end{split}
```

AverageInput first uses the generic complex integrals for both signs. The two signs of the spectral argument use the same smooth eigenvalue hypothesis, as does each exchange of level. It makes no specialization to the arithmetic coefficients or onset of the later prime application in the source. The exact common-table identity is used before projecting the coefficient square mass onto the coprime subfamily.

For the literal comparison with the [marked calculation](../marks/Distribution.md), take $F=\max\{\tau_2(l):l\in\mathbb N,\ L\le l\le4L\}$ and write $Y_{\rm paper}=2\pi Y$ and $P_0=VC/D$. The known lower bound $Y_{\rm paper}\ge10^7$ is more than enough, since $2\pi\cdot100e^6<10^7$. The factors involving $\log Y$ and $C/(2\pi)$ only decrease. We have
$\min(1,4t^2)\le4\min(1,t^2)$ and $4e^{4200000}<e^{10^7}$. Thus this yields the entire averaged inequality **used** in the argument, with precisely the $\min(1,(P_0/P)^2)$ loss used there. No comparison between signed sums with two different cutoffs is necessary. We need neither a later threshold nor all of the other conclusions in [Peng (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26).

See the external hypothesis and its exact projection for the classical theorem, the pointwise equation and the formal reduction to the condition required in both spectral exchanges.
