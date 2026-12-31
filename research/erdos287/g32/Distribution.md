# A weighted prime estimate below the half level

Use $k,X,V=\log X,D,W$ from [the forms](Forms.md). In particular $H=\log V\ge e^{300}-1,\ DW<V^{.001},\ 93.43<\log k<93.45$. This is a classical large-sieve argument with an explicit treatment of small conductors. It requires neither a zero-free half-plane nor an assumption about exceptional zeros.

For $X\le x\le2DX$, write

```math
E(m,x)=\max_{(a,m)=1}
 \left|\sum_{\substack{p\le x\\p\ {\rm prime}\\ p\equiv a\bmod m}}\log p
                 -\frac{x}{\varphi(m)}\right|.
```

There is at most one extra prime $p_*>Z=k^3,\ p_*\nmid W$ to omit throughout. Put $W'=Wp_*$ if there is one, or $W'=W$ otherwise. For **every** slope $A_i$, $F=A_i W$, we will show

```math
(1+V)^{2k}
 \sum_{\substack{q\le X^{.496}\\ (q,W')=1\\q\ {\rm squarefree}}}
 (4k)^{\omega(q)} E(Fq,x)
 \le x \exp(-.2 V^{.1}).                                      \tag{D}
```

Here $\omega$ counts distinct prime divisors. The same omission works simultaneously for every label and both endpoints. There is no need to determine whether the exceptional character exists to prove existence of a pair.

## 1. The small conductors

Let $R=\exp(V^{.1})$ and $Y_0=\exp(V^{.4})$. By [Thorner and Zaman v4, Lemma 2.3, Corollary 2.5 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4#page=4) the primitive characters of conductor at most $Y_0$ have no zeros with

```math
|\gamma|\le Y_0,\qquad \beta\ge1-\frac{1}{20\log Y_0}
```

except possibly one real simple zero of a primitive quadratic character. The factor 20 covers $2\cdot9.645908801$. If present, its conductor $r_*>400000$ satisfies
$1-\beta\ge100/(\sqrt{r_*}\log^2 r_*)$. The odd part of a primitive quadratic conductor is squarefree and its 2-part divides 8. Indeed the kernel of reduction at an odd prime has odd order, and units congruent to 1 modulo 8 are squares at every higher 2-power by lifting. If all its primes divided $W$, we would have $r_*\le8W\le8V^{.001}$ and the lower bound would exceed $1/(20V^{.4})$. Omit **one** prime factor outside $W$ if the zero occurs in this region. In particular this omitted prime exceeds $Z$.

For any integer modulus $10^5\le b\le R^2$ avoiding the omitted prime and any reduced class, the following uniform estimate holds with the von Mangoldt weight $\Lambda$:

```math
\frac{\varphi(b)}x\left|\psi(x;b,a)-\frac{x}{\varphi(b)}\right|
 \le Y_0^{-1/5}.                                                \tag{1}
```

Here $\psi(x;b,a)$ includes prime powers. To see this, use [Bennett, Martin, O'Bryant and Rechnitzer v3, Proposition 6.2](https://arxiv.org/pdf/1802.00085v3#page=62) with smoothing order 4, height $Y_0$, $\delta=Y_0^{-1/4}<(x-2)/(4x)$. Their [equations (2.2)–(2.6)](https://arxiv.org/pdf/1802.00085v3#page=12) use only zeros in the open critical strip. At fixed $b$, each primitive character of conductor dividing $b$ induces just one character, with the same strip zeros. For $T\ge Y_0$, [Thorner and Zaman, Lemma 2.8](https://arxiv.org/pdf/2208.11123v4#page=5) bounds the count over all conductors through $T$ and heights through $T$ by $.64T^3\log T$. We use $b\le R^2<Y_0$.

* Above height $Y_0$ the smoothing coefficient is at most $16(1+4\delta)^5\delta^{-4}\le100Y_0$. On dyadic blocks $2^jY_0<|\gamma|\le2^{j+1}Y_0$ use the count just stated and the denominator $|\gamma|^5$. The total is at most $10^4\log(Y_0)/Y_0$.
* Through $Y_0$, reflection in the critical line also gives $|\beta+i\gamma|\ge1/(20\log Y_0)$. The sum, including the factor $1+2\delta$, costs at most $50Y_0^3(\log Y_0)^2\exp(-V^{.6}/20)$.
* Add $2\delta$ and the explicit term $(\varphi(b)/x)(\log b\log x/\log2+.2516b\log b)$. The latter is less than $X^{-1/2}$. The four bounds sum to less than $Y_0^{-1/5}$. For example $V^{.6}/20>10\log Y_0$ and $Y_0^{.05}>10^8(\log Y_0)^2$.

For any primitive $\chi$ of conductor $r\le R$ avoiding the omission, apply (1) at $b=Wr$. This belongs to the stated range, has no omitted prime and is a multiple of $r$. Multiply each reduced progression by its character value and sum. Restore any missing prime powers at primes dividing $b$, at cost $\omega(b)\log x\le10V^2$. With $\delta_\chi=1$ just for the primitive principal character, this gives

```math
\left|\psi(x,\chi)-\delta_\chi x\right|\le xY_0^{-1/6}.          \tag{2}
```

This treatment includes the principal term and does not require an unspecified threshold in a prime number theorem.

## 2. All conductors together

Set $Q=X^{.497}$. Sum first over **all** moduli $m\le Q$ avoiding the possible omitted prime. Orthogonality and induction from primitive characters bound the error for each progression with the von Mangoldt weight by

```math
10V^2+\frac1{\varphi(m)}
 \sum_{r\mid m}\ \sum_{\chi\bmod r}^{*}
                |\psi(x,\chi)-\delta_\chi x| .
```

As before, the additive term pays for prime powers lost on inducing. The total coefficient on each conductor $r$ is at most

```math
\sum_{s\le Q/r}\frac1{\varphi(rs)}
 \le \frac{10V}{\varphi(r)} .
```

Indeed $\varphi(rs)\ge\varphi(r)\varphi(s)$ and $\sum_{s\le Q}1/\varphi(s)\le (1+\log Q)\prod_p(1+1/(p(p-1)))\le e(1+\log Q)$, by expanding $s/\varphi(s)$ over squarefree divisors. The small-conductor total is thus at most $10VRxY_0^{-1/6}$.

For $U<r\le 2U,\ R\le U<Q$, use [Akbary and Hambrook, Theorem 1.2](https://www.cs.uleth.ca/~akbary/EBVT-Final.pdf#page=2) with parameter $2U$. The sum of $r/\varphi(r)$ times the absolute primitive sums is at most

```math
49\left(4x+8\sqrt x\,U^2+6\cdot2^{3/2}x^{2/3}U^{3/2}
                       +10x^{5/6}U\right)(\log x)^{7/2}.
```

There is no primitive principal character here. Multiply by $10V/U$ to insert the conductor coefficient. There are at most $2V$ dyadic blocks and $V\le\log x\le2V$. Their sum is bounded by

```math
10^7 V^6 x\left(R^{-1}+ X^{-.003}+X^{-.08}+X^{-1/6}\right)
```

since $U\le Q$. Passing from $\Lambda$ to the prime weight costs at most $10 Q\sqrt x\,V^2$, by summing integer bases for powers of exponent at least two. Including $10QV^2$ for induction errors gives

```math
\sum_{m\le Q,\ p_*\nmid m} E(m,x) \le x\exp(-.8 V^{.1}).         \tag{3}
```

The subscript involving $p_*$ is dropped when absent. For the last comparison $30\log V<V^{.1}/10$, $V^{.4}/6>4V^{.1}$ and $.003V>4V^{.1}$ are more than sufficient.

## 3. Reinstating the expansion coefficients

We have $Fq\le V^{.001}X^{.496}\le Q$, with distinct moduli for distinct $q$ at fixed $F$. The trivial estimate $E(m,x)\le10xV/m$ uses at most $x/m+1$ terms and $m/\varphi(m)\le e(1+\log m)$ by the same divisor expansion. Apply Cauchy–Schwarz with (3). The left side of (D) is bounded by

```math
x (1+V)^{2k}\exp(-.4V^{.1})
 \left(10V\prod_{p\le X}(1+16k^2/p)\right)^{1/2}.
```

For $p\le X$, $1/p\le e/p^{1+1/V}$, so $\sum_{p\le X}1/p\le e\log\zeta(1+1/V)\le3\log(1+V)$. The log of the prefactor apart from $x$ and the exponential is below $30k^2\log(1+V)<.2V^{.1}$, since $\log k<94,\ \log V\ge e^{300}-1$. This proves (D). Only the cited classical, explicit estimates were used here. They are external mathematical inputs, not kernel-checked in this project.
