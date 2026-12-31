# A single quotient in the smooth-factor calculation

> For the G41 parameters apply [correction 2](../g41/Review.md#corrections-and-conventions). The zero determinant exponent bound there is $-.009$.

Use the Type I alternative of [Preparation](Preparation.md). For this calculation $M=x^m,N=x^{1-m}$ are ideal lengths, distinct from the maximum. Write the main divisor as $r_0s_0$ in dyadic ranges of lengths $R=x^r,S=x^s$. Here and below a dyadic range of length $D$ means integers in $[D,2D)$, subject to all retained restrictions. On large blocks

```math
.5-5\cdot10^{-11}\le\theta+r+s,\quad r+s\le.591,\quad
 r\le.185,\quad s\le.406,\quad m\ge.465,\quad Q=x^\theta,\quad 0\le\theta\le.019 .
```

Indeed reboxing the products loses at most three factors of two at the lower cutoff. We allow the wider upper bound for a separate test of marked products. The proof assumes separated coefficients with the preceding size controls. The letters $F,a_0,A,B',b$ retain the meanings in (6).

## Restore a smooth variable

Write the smooth factor as $l$ and the rest as $n_0$. On $l$ replace the sharp interval on its actual scale $M_0$ by its convolution in that scale with $10^{20}+1$ uniform densities each on a centered interval of radius $1/((10^{20}+1)E_{.1})$. Multiply by $1$ or the original logarithm. The support and derivative bounds of [Spectral](Spectral.md) hold. For order $j\le10^{20}$ differentiate $j$ different densities in the convolution, with total variation per differentiation $(10^{20}+1)E_{.1}$. The logarithm is smooth on this support, with derivatives of order $j>0$ at most $3^j j!$. The change costs below $x/E_{.1}^{1/2}$ per original box, since at most $4M_0/E_{.1}+4$ integers are affected at each $n_0$. Use its actual length $N_0$, $M_0 N_0\le x$, and the compatible divisor and coefficient bounds prior to Fourier separation.

Expand the roughness test by inclusion-exclusion through $\lfloor v^{.2}\rfloor$ primes up to $z_0$. The omitted terms vanish unless $\omega(l)>v^{.2}$, when their absolute sum is at most $2^{\omega(l)}\le\tau_2(l)^3/E_{.2}$. Summing this loss as before with the ordinary third divisor moment gives at most $x/E_{.2}^{1/2}$. The retained divisors $e_0$ are at most $E_{.45}$. Fix one and write $l=e_0 l'$, $n=e_0 n_0$. We have at most $E_{.45}$ choices to pay against a **power** saving. The variable $l'$ now has scale $L=M_0/e_0$, with product $l'n$. Keep only $(n,Fqr_0s_0)=1$. This is necessary for both actual and comparison terms. Keep the separated coefficients, including the full auxiliaries $q,b$.

## Poisson and the fixed corrections

Poisson summation in $l'$ modulo $Fqr_0s_0$ gives a zero term $L\widehat g(0)/(Fqr_0s_0)$. The comparison averages over $l'$ in one class at $F$ and coprime to $qr_0s_0$, divided by $\varphi(qr_0s_0)$. It differs from that zero term by at most
$10(1+v)\tau_2(qr_0s_0)/\varphi(qr_0s_0)$.
Use Möbius inversion and total variation of the smoothed interval with its optional logarithm. Coprimality with $F$ of the divisors in that inversion gives the density exactly. Summing the rounding errors costs at most $N x^{10^{-9}}$ including all fixed losses and labels.

Put $H=QRS/M$. For nonzero signed $h$ through $x^{10^{-14}}H$ the phase is

```math
e\left( \frac{Ah\overline{B'Fqn}}{r_0s_0}
       + \frac{bh\overline{Fr_0s_0n}}q
       + \frac{a_0h\overline{qr_0s_0n}}F \right).
```

When a modulus is 1 the corresponding phase is trivial. Use the tail and Fourier separation in Spectral. Crucially for fixed $q,s_0,n$, **both** corrections are constant once one fixes

```math
j=h\overline{r_0}\pmod{Fq}.
```

There is no requirement that $j$ be a unit. Keep $(r_0,Fq)=1$. Summing the weighted correction over the labels costs at most $E_{.034}$. The separated weight in $r_0,h$ has no dependence on $s_0,n$. In particular the main-bin coprimality between $r_0$ and $s_0$ follows from their colors on the support. It need not be tested again inside the sum.

## First square

Use Cauchy outside over $q,s_0,n,j$ with count at most $Q^2 S N$ up to the fixed losses. The inner sum is

```math
I=\sum_{\substack{r_0,h\\h=jr_0\bmod Fq\\(B'Fqn,r_0s_0)=1}}
      \rho_q(r_0,h)e\left(\frac{Ah\overline{B'Fqn}}{r_0s_0}\right).
```

Rotate or remove all other outside weights first. Before opening the square extend in $s_0,n$ with the nonnegative cutoff of (S), taking the true scales $S,e_0 N_0$. Keep the displayed joint inverse condition, which holds on the original support. Let $\mathcal N$ be this sum of squares over $q,j,s_0,n$. Ignoring for the moment factors listed at the end, the relative square of the original nonzero term divided by $x^2$ is bounded by

```math
\frac{Q^2 S N}{x^2}\left(\frac{M}{QRS}\right)^2\mathcal N
                  =\frac{M}{x R^2 S}\mathcal N.                       \tag{8}
```

On opening, put $\delta=h_1r_2-h_2r_1$, using $r_i$ for two copies of $r_0$. Summing $j$ imposes $Fq\mid\delta$ with multiplicity one. Write $H_+=2x^{10^{-14}}H$, assuming $H_+\ge1$. There are at most $100 RH_+(1+v)$ proportional quadruples. For a direct count write $r_i=g l_i$ with $(l_1,l_2)=1$. Then $h_i=y l_i$ for the same nonzero signed integer $y$. At fixed $\max l_i=l\le2R$ there are at most $2l$ pairs, $2R/l$ multipliers and $2H_+/l$ choices for $y$. When $\delta=0$, sum over **every** $q$, and bound the two free sums by their lengths. The resulting relative bound is

```math
\frac{M}{x R^2 S}\,Q RH S N = \frac{Q^2 S}M .
```

Here and below replace $H_+$ by $H$ only after charging the ratio.

For $\delta\ne0$, the difference of inverses, lifted to denominator $r_1r_2s_0$, gives entries

```math
(u,v',w,c,z)=(B'Fq,r_1r_2,A\delta,s_0,n).
```

Indeed a joint inverse modulo $r_1r_2s_0$ also works for both original denominators, and the condition is exactly $(uz,v'c)=1$. No pairwise coprimality of $r_1,r_2$ was added. The coefficient has squared norm at most $R^2 H_+^2$ up to small losses. To see this, count first representations before squaring. For each quadruple $q\mid\delta$ costs at most $\tau_2(|\delta|)$. For a second representation of a fixed entry the ordered factor pair of $v'$ costs at most $\tau_2(v')$. For each such pair the line of frequency solutions has at most $1+4H_+\gcd(r_1,r_2)/R$ points. In using this last bound, group by the pair **before** summing. Cauchy on the possible factorizations costs the above divisor factor and leaves the square for the very same pair. Thus it suffices to use

```math
\sum_{r_1,r_2\le2R}(r_1,r_2)
                \le\sum_{d\le2R}d(2R/d)^2\le4R^2(2+v)
```

and $H_+/R<1$. All counts allow complex weights via their absolute upper bounds.

## Check the substituted lengths

On the logarithmic scale put $h_*=\theta+r+s-m$. A surviving frequency has $h_*\ge-.000001$. For (S) use exponents

```math
(\theta,2r,r+h_*,s,1-m).
```

The first index exceeds 1 even at $q=1$, by $F>1$. The norm times the factor in (8) has exponent $\theta-1$. The dual length before rounding has exponent $2r+s+m-1>.01$ and is below $\theta+2r-.002$. The third length is below $\theta+2r-.01$. The minimum logarithmic spectral argument, ignoring its numerical factor, exceeds .10. All upper lengths and the argument are below $x^3$. In order, twice the exponent after the three square-root payments is

```math
2(\theta-1)+
 \begin{cases}
 s+1-m+2\theta+4r,\\
 2s+1-m+\theta+3r,\\
 2(1-m)+r+h_*+\theta .
 \end{cases}
```

Each is less than $-.0001$. Also $h_*-r<-.03$ and $2\theta+s-m<-.020$. The linear implications from the stated domain are proved in [G39Costs.smooth](lean/G39Costs.lean), independently of the calculation from the raw substitutions in [ledger.py](ledger.py).

These estimates allow a total added exponent $10^{-8}$ in each bound before taking the final square root. Indeed there are fewer than 100 length factors in these products or in one application of (S), including dual rounding, absolute Fourier norms and the dyadic enlargement. Each costs at most $x^{10^{-12}}$ in addition to its indicated power. There are fewer than $10^6$ fixed or divisor factors of the kinds in Spectral even counting the weights and squared multiplicities. Their combined cost fits $x^{10^{-12}}$. The number of short-divisor restoration terms, dyadic subdivisions, signs and Fourier costs in Preparation also fits this last allowance with room. This gives a power saving of at least $10^{-6}$ relative to $x$ after the square root for the nonzero calculation. The roughness and smoothing errors were already summed independently.
