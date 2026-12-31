# Effective estimates before dispersion

These estimates are for the sample of [Setup](Setup.md). They use a possible omitted prime. All sums in the prime estimate use the von Mangoldt function. The references and precise inputs are listed in [Sources](Sources.md) and [G32 Inputs](../g32/Inputs.md). Put

```math
Y=\exp(B^{.4}),\quad R_c=\exp(v^{.1}),\quad z_0=\exp(v^{1/4}),\quad \tau=5\cdot10^{-11}.
```

Use $B=\log M$ to make **one** reservation across the endpoints, before choosing the shifts. The following power comparisons have very large margins. For example $\log v>5000J k^2$ gives
$10^{100} k^{100}(1+\log v)^{100}<v^{.001}$ and
$10^{100}2^{k^{1.8}}(1+\log v)^{100}<v^{.001}$
by taking logs, checking at the lower endpoint and noting the derivative in $\log v$. These pay for the small constants and logarithmic losses below.

## Fixed classes and complete moduli

Thorner–Zaman, Lemma 2.3, Corollary 2.5 and Theorem 2.6, allow at most one exceptional zero among primitive characters through conductor $Y$ with
$|\Im s|\le Y,\ \Re s\ge1-1/(20\log Y)$, since $2\cdot9.645908801<20$. The possible character is quadratic with conductor $r_*>400000$ and $1-\beta\ge100/(\sqrt{r_*}\log^2 r_*)$. This implies $r_*> B^{.7}$, because $B^{.05}>10\log^2 B$. A primitive quadratic conductor has squarefree odd part and 2-part at most 8. Thus a factor $p_*>2k$ exists, since $\log8+2k\log(2k)<.7\log B$. Reserve this prime if necessary. It is at most $Y$ and below $X^{10^{-12}}$. All moduli and conductors used below avoid it.

For $x^{.001}\le y\le 2x,\ 10^5\le l\le\exp(3v^{.1})$, the discrepancy in a reduced class modulo $l$, multiplied by $\varphi(l)/y$, is at most $Y^{-1/5}$. Here are the substitutions. Use Bennett–Martin–O'Bryant–Rechnitzer, Proposition 6.2 and (2.5)–(2.6), with order 4, height $Y$ and smoothing $\delta=Y^{-1/4}<(y-2)/(4y)$. Strip zeros are counted on the inducing primitive conductor, once per induced character at $l$. For heights through $Y$, reflection gives the lower bound $1/(20\log Y)$ also on the absolute zero height in the complex plane, meaning $|\rho|$. By Thorner–Zaman Lemma 2.8 the count through conductor and height $T\ge Y$ is at most $.64T^3\log T$. Thus low zeros cost at most
$50Y^3\log^2Y\exp(-v^{.6}/21000)$.
For higher zeros use the factor $16(1+4\delta)^5\delta^{-4}\le100Y$, denominator at least $|\Im\rho|^5$ and the same count on successive doubled intervals. This costs at most $10^4\log Y/Y$. Add $2\delta$ and at most
$\varphi(l)(\log l\log y/\log2+.2516l\log l)/y$.
These fit the claim. Taking $l=Wr$ for each primitive character modulo $r\le R_c$, summing the classes against that character and restoring at most $10v^2$ lost prime powers gives

```math
|\psi(x,\chi)-1_{\chi\ {\rm principal}} x|\le xY^{-1/6}. \tag{2}
```

The fixed class modulo $F$ itself satisfies the preceding progression estimate.

Let $H=x^{1/2-\tau/2}$, and $E(l)$ denote the largest absolute class discrepancy at $x$ before normalization. Character orthogonality and induction cost at most $10v^2$ per modulus plus the primitive sums divided by $\varphi(l)$, the principal main term removed. The total multiplier for each conductor $r$ is at most $10v/\varphi(r)$, since $\sum_{d\le x}1/\varphi(d)\le e(1+v)$ by the squarefree divisor expansion. Small conductors therefore cost $10v R_c xY^{-1/6}$. For $U<r\le2U,\ R_c\le U\le H$, Akbary–Hambrook, Theorem 1.2 with parameter $2U$, bounds the sum with weights $r/\varphi(r)$ by

```math
49 v^{7/2}(4x+8\sqrt x\,U^2+6\cdot2^{3/2}x^{2/3}U^{3/2}+10x^{5/6}U).
```

Multiply by $10v/U$ and sum at most $2v$ blocks. Since $\tau v/2>10 v^{.1}$, this gives

```math
\sum_{l\le H,\ p_*\nmid l} E(l)<x e^{-.8 v^{.1}}. \tag{3}
```

For exponents $a\le10^{20}k$, the cost of weighting each summand by the divisor function to power $a$ gives an upper bound $xe^{-.3 v^{.1}}$. Apply Cauchy, $E(l)\le100x(1+v)^2/l$ and $\sum_{l\le x}\tau_2(l)^{2a}/l\le(1+v)^{2^{\lceil 2a\rceil}}$. Here $\tau_j$ counts ordered factorizations into $j$ positive factors. The inequality $\tau_2(n)^b\le\tau_{2^b}(n)$ for integer $b$ follows prime by prime, for example by sorting the $b$ divisor exponents and recording the subset of indices at each level as one of $2^b$ colors.

## Small characters on a short convolution

Let $\beta$ be a convolution of at most eight factors on independent intervals of product length scale $N$. Each factor has coefficient $1,\log$ or $\mu$, restricted to integers with no prime $\le z_0$. At least one interval has lower endpoint $T\ge x^{1/128}/2$. The ratio of the product endpoints is at most 2 and the upper product endpoint is at most $2x$, as used here and in (5). Take any nonprincipal character with primitive conductor at most $\exp(2v^{.1})$ avoiding the reservation. Allow a coprimality restriction with $d\le x^3$ on the product, including the primes lost on induction. Then

```math
\left|\sum_{(n,d)=1}\beta(n)\chi(n)\right|
                         \le N\tau_2(d)^3\exp(-.6v^{.15}).          \tag{4}
```

Here one may first take the primitive character and include the induction restriction in $d$.

For the Möbius factor put $\lambda=(100B^{.4})^{-1}, H_0=\exp(v^{.2}), a=\exp(-v^{.15})$. The disk of radius $3\lambda$ about $1+2\lambda+it,\ |t|\le H_0$, is zero-free by the reservation. On it the character period and partial summation give $|L(s,\chi)|\le2r(|t|+6)$ for the primitive character of conductor $r$. For the analytic logarithm take the Euler value at the center, bounded by $\log(1+1/(2\lambda))$. Borel–Carathéodory at radius $5\lambda/2$, with coefficients 10 and 11, gives $|1/L(s,\chi)|\le\exp(13v^{.2})$ between real parts $1-\lambda/2$ and $1+1/v$ up to height $H_0$.

For $x^{.003}\le t\le4x$, smooth the endpoint of the sum of $\mu(n)\chi(n)$ through $t$ by multiplying it by $\exp(u_1+\cdots+u_{100})$ with independent uniform $u_j\in[0,a]$. Invert the smoothed step on $\Re s=1+1/v$, obtaining the integral of

```math
\frac{t^s}{sL(s,\chi)}
                     \left(\frac{e^{as}-1}{as}\right)^{100}
```

with measure $ds/(2\pi i)$. Move to $1-\lambda/2$ up to height $H_0$. The original tails and the two horizontal integrals together cost at most $300(v+e^{13v^{.2}})t(3/(a H_0))^{100}$. On the new vertical line the cost is at most $100t(\log H_0)\exp(13v^{.2}-.0015\lambda v)$. Both bounds are below $ta^2$. At most $201at$ terms change upon smoothing. Thus the unsmoothed bound is $205at$.

Remove all primes $\le z_0$ or dividing $d$ from the factor by convolving $\mu\chi$ with $\chi$ on integers supported on those primes. For coefficient 1 interchange these two functions and use the character period. Use partial summation for coefficient $\log$. For convolution divisors $l\le\sqrt T$ the remaining endpoints exceed $x^{.003}$. The whole reciprocal multiplier is bounded by $(2+v)^{40}\tau_2(d)^3$. Its portion with $l>\sqrt T$ is bounded by this times $\exp(-v^{3/4}/300)$, by using $T^{-1/(2\log z_0)}$ and the Euler product with exponent $1-1/\log z_0$. For $p\le z_0$ the log of each factor is at most $4e/p$ and $\sum_{p\le z_0}1/p\le3\log(1+\log z_0)$ by comparison with zeta at $1+1/\log z_0$. Each additional prime costs at most 2. The remaining factors together have absolute sum at most $2^{12}(N/T)(2+v)^8$. This proves (4).

## Ratio estimate keeping the fixed class in both columns

Let $\beta_0$ be $\beta$ restricted to a single unit class modulo $F$, and let $\alpha$ be any short coefficient bounded by $(2+v)^8\tau_2(n)^8$. Both have support in $[N,2N]$. For $H_1\le N e^{-3\sqrt v}$,

```math
\sum_{\substack{h\le H_1\\(h,F)=1,\ p_*\nmid h}}
 \left|\sum_{\substack{u=t\bmod h\\(ut,h)=1}}\alpha(u)\overline{\beta_0(t)}
       -\frac1{\varphi(h)}\sum_{(ut,h)=1}\alpha(u)\overline{\beta_0(t)}\right|
 \le N^2 e^{-.5v^{.1}}.                                         \tag{5}
```

Subtract the principal character. Group the rest by primitive conductor $r>1$, $h=rd$, using $1/\varphi(rd)\le1/(\varphi(r)\varphi(d))$. For $r\le R_c$ expand the fixed class of $\beta_0$ in characters modulo $F$, of total absolute coefficient one. The product of each with the primitive character at $r$ is **still nonprincipal** since $(r,F)=1$. Its conductor divides $rF$ and avoids the reserved prime. Apply (4) with extra coprimality $dF$. The loss $\tau_2(F)^3\le F^3$ is harmless. Using the trivial divisor sum bound for $\alpha$, $\sum_{d\le x}\tau_2(d)^3/\varphi(d)\le 10(2+v)^{10}$, this part costs at most $N^2 F^3 R_c (2+v)^{1000}e^{-.6v^{.15}}$.

Above $R_c$, fix $d$, keep both coprimality restrictions inside the coefficients and apply the multiplicative large sieve to each on $U<r\le2U$. Cauchy gives at most $(2N+4U^2)\|\alpha\|_2\|\beta_0\|_2/(U\varphi(d))$. Their norm product is at most $2N(2+v)^{66000}$ by the divisor moment of order 16. Sum over $d$ and at most $2v$ blocks with $U\le H_1$. The factor $U/N\le e^{-3\sqrt v}$ and $1/U\le e^{-v^{.1}}$ give (5). This use of a moving modulus coprime to $F$ needs no second restoration of the fixed class. No uniform estimate in one short progression was assumed.
