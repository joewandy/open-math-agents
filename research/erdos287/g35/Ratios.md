# The short character estimate with an omitted prime

This completes the [second route](Classical.md). The issue is explicit in [Peng, the paragraph before §7](https://hexagonmath.org/pdf/2612.00039v1#page=21). An ordinary mean theorem for primes up to the square root does not supply cancellation on the short side of the larger blocks. We use the same rough convolutions as [Lemma 5.6](https://hexagonmath.org/pdf/2612.00039v1#page=16) and retain the omitted prime in the restriction on the ratio modulus.

As before $v=\log x$, $B=\log M$, $.99B\le v\le 1.01B$. Write $w_0=\exp(v^{1/4})$, $R=\exp(v^{.1})$. The powers used below have large margins. For example $\log v\ge (8000J k^2)\log 2$ and $k>2^{5600}$, so $v^{.001}$ dominates $10^{100} k^{100}(1+\log v)^{100}$. For any power comparisons involving a positive difference at least .001 here, taking logs reduces them to the lower endpoint and a decreasing ratio.

## 1. An explicit smoothed Möbius bound

Suppose $\chi$ is primitive nonprincipal of conductor $r\le R$ avoiding the reserved prime. Put

```math
\eta=(100 B^{.4})^{-1},\qquad H=\exp(v^{.2}),\qquad a=\exp(-v^{.15}).
```

For $|t|\le H$ use the disk about $1+2\eta+it$ of radius $3\eta$. It is in the zero-free strip of Classical and below height $Y_0$. On this disk use the analytic logarithm of $L(s,\chi)$ matching its Euler-product value at the centre. By the character period and partial summation $|L|\le 2r(|t|+6)$, so $\Re\log L\le 1.1v^{.2}$. At the centre the absolute logarithm is at most $\log\zeta(1+2\eta)\le\log(1+1/(2\eta))<.01v^{.2}$. Borel–Carathéodory at radius $5\eta/2$ gives

```math
|1/L(s,\chi)|\le\exp(13v^{.2})
       \quad(1-\eta/2\le\Re s\le 1+1/v,\ |\Im s|\le H).
```

The two coefficients in this bound on the logarithm are 10 and 11. The disk centre moves with the width of the region.

For $x^{.003}\le T\le 4x$ average the endpoint $T\exp(u_1+\cdots+u_{100})$ over $0\le u_j\le a$ with the uniform probability measure. For the summatory function of $\mu(n)\chi(n)$ the resulting integral is

```math
\frac1{2\pi i}\int_{(1+1/v)}
       \frac{T^s}{s L(s,\chi)}
             \left(\frac{e^{as}-1}{as}\right)^{100}ds.
```

This is Perron inversion after convolution with the 100 uniform intervals. Equivalently invert the smoothed step function first, then sum the absolutely convergent Dirichlet series. Endpoint equalities in the average have measure zero.

The original tails beyond $H$ cost at most $100vT(3/(aH))^{100}$, using the absolutely convergent series. The two horizontal integrals to the new line $1-\eta/2$ together cost at most $100T\exp(13v^{.2})(3/(aH))^{100}$. For the new vertical integral use $|(e^{as}-1)/(as)|\le e^{2a}$ and $\int_{-H}^H |1-\eta/2+it|^{-1}dt<10\log H$. Its cost is at most

```math
100T (\log H)\exp(13v^{.2}-.0015\eta v).
```

Each is below $T a^2$. The number of terms added in the averaging is at most $201a T$. Hence

```math
\left|\sum_{n\le T}\mu(n)\chi(n)\right|\le 205a T.       \tag{1}
```

No numerical exponent saving uniform in all conductors is used.

## 2. Enforce the same roughness and coprimality

In a retained short box of scale $N_1=x^\nu$, the prime calculation has at most eight factors. The largest in the selected subproduct has length parameter $T\ge x^{1/128}$ by the .065 lower bound of [G23](../g23/weighted/distribution.md). The interval endpoints are between $T/2$ and $2T$. Let $d\le x$ impose additional coprimality. For a Möbius factor convolve $\mu\chi$ with $\chi$ supported on integers all of whose primes are at most $w_0$ or divide $d$. The Euler factors show that this deletes exactly the prohibited primes. For an ordinary factor convolve $\chi$ with the corresponding restriction of $\mu\chi$ instead. Use partial summation for a logarithmic factor.

For a convolution divisor $l\le\sqrt T$, both remaining endpoints exceed $x^{.003}$. Apply (1) or the character period. For larger $l$ use the trivial bound and

```math
\sum_{l>\sqrt T}\frac{1_{\text{supported}}(l)}{l}
 \le T^{-1/(2\log w_0)}
 \prod_{p\le w_0\ {\rm or}\ p\mid d}(1-p^{-1+1/\log w_0})^{-1}
 \le e^{-v^{3/4}/256}\tau(d)^3(2+v)^{40}.
```

Indeed the logarithm of each factor for $p\le w_0$ is at most $4e/p$, and $\sum_{p\le w_0}1/p\le3\log(1+\log w_0)$ by the Euler product. Each extra factor costs at most 2. For the smaller divisors the same product without the exponential prefactor bounds their reciprocal sum.

The remaining factors have total absolute sum at most $2^{12}(N_1/T)(2+v)^8$ on the box, using the product of the individual lengths up to their bounded endpoint ratios. Any ratio $e^{O(v^{1/50})}$ from normalizing exponents can instead be included as $e^{10v^{1/50}}$ below. We use the actual dyadic size $N_1$ in the large sieve. Thus for the short coefficient $\beta_n$ before imposing its fixed class we obtain

```math
\left|\sum_{(n,d)=1}\beta_n\chi(n)\right|
                 \le N_1\tau(d)^3 e^{-.6v^{.15}}.                      \tag{2}
```

The reversed calculation has a single prime of length at least $x^{.054}$. The estimate of Classical, removing powers and primes dividing $d$, gives (2) directly. The product assignments are unchanged by choosing the labelled prime in a different bin.

## 3. The ratio average and its use in the square

In (15) of Peng restrict the moduli $h$ to those avoiding $p_*$. The other short coefficient $\alpha$ can include the fixed class modulo $F$. Its absolute bound and that of $\beta$ are $(2+v)^8\tau(n)^8$ on the dyadic interval. For $H_1\le N_1 e^{-3\sqrt v}$ we claim the following bound, uniform in the unit ratio.

```math
\sum_{\substack{h\le H_1\\p_*\nmid h}}
 \max_{(c,h)=1}\left|
 \sum_{\substack{m\equiv cn\bmod h\\(mn,h)=1}}\alpha_m\beta_n
 -\frac1{\varphi(h)}\sum_{(mn,h)=1}\alpha_m\beta_n
 \right|\le N_1^2 e^{-.5v^{.1}} .                                  \tag{3}
```

When there is no reservation drop the restriction. Orthogonality cancels the principal character. Group the rest by conductor $r$, writing $h=rd$. Use $1/\varphi(rd)\le1/(\varphi(r)\varphi(d))$. For $r\le R$ use (2), the trivial absolute sum for $\alpha$ and at most $\varphi(r)$ primitive characters. The resulting bound is at most

```math
N_1^2 R e^{-.6v^{.15}} (2+v)^{1000}.
```

For example $\sum_{d\le x}\tau(d)^3/\varphi(d)\le 3(1+v)^9$ by $d/\varphi(d)\le e(1+\log d)$ and the eight-factor divisor bound. For $U<r\le2U$ above $R$, fix $d$, put both coprimality restrictions in the coefficients and use the multiplicative large sieve as in the last part of Lemma 5.6. This costs at most

```math
(2N_1+4U^2)\|\alpha\|_2\|\beta\|_2/(U\varphi(d)).
```

The product of the norms is at most $2N_1(2+v)^{66000}$ by the divisor moment of order 16. Summing the reciprocal totients and at most $2v$ blocks gives less than $100N_1^2(2+v)^{66004}e^{-v^{.1}}$. This proves (3).

A change of cutoff in the **outer weights** is essential. In [G22 shared distribution, steps 3–4](../g22/adversarial/shared-distribution.md) the price $(2k)^{2v^{1/3}}$ for the projected labels would be too large for (3). Truncate the number of distinct prime factors of each of $s_0,q,r_1,r_2$ at $v^{.07}$ in those steps. This is unrelated to the Type I rough-variable truncation, which is left unchanged. On an excess the inequality
$1_{\omega(j)>v^{.07}}\le e^{-v^{.07}}\tau(j)^2$
adds only fixed divisor powers in the base-region estimates or the reciprocal sums. Even allowing a Cauchy square root the relative cost before the $e^{12v^{.01}}$ box count is below $e^{-.2v^{.07}}$ by (D1). This still absorbs every fixed power of the common-divisor cutoff $Y=e^{v^{1/16}}$ used there.

The ratio modulus is $h=F\Delta s_0 q\le N_1 e^{-3\sqrt v}$, prime to $p_*$. The modulus length follows from the original power margin, which we keep. At fixed $h,\Delta$ the split and label count is at most $(2k)^{2v^{.07}}$. All truncated divisor weights, reciprocal sums over the other moduli, fixed classes, factors of $\Delta$ and these splits together cost less than $\exp(v^{.1}/10)$. For instance their logarithms are bounded by $10^{30}(1+\log k)v^{.07}+10^{30}v^{1/16}+10^{30}v^{.001}$ using the same powers in (D1). This also covers restoration of the second short class by (2) for conductors dividing $F$, since the extra divisors have at most $4v^{.07}$ prime factors apart from $F$ and $\Delta$, whose logarithms are at most $v^{.001}$ and $v^{1/16}$. Thus the loss of a square-root exponent in (3) changes none of the retained main terms.

This supplies the small-conductor and ratio inputs to the proof with $p_*$ omitted. It does not check the spectral theorem, the dispersion proof after ratio averaging, or the transfers from the complete sums. Those are still paper dependencies of the result.
