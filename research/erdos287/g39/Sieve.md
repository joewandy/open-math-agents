# A direct error bound for the two linear sieves

This proof replaces the appeal to the numerical sieve table in [Price](Price.md) and [the marked return](marks/Return.md). It concerns expectations in the independent model **after** the arithmetic distribution step. The argument works with the actual strict prefix tests on both signs. The continuous functions are the usual linear sieve functions. We include the normalization at 2.

## Why check the constant again?

In [Bordignon, Johnston and Starichkova, arXiv v6, pp. 15–16](https://arxiv.org/pdf/2207.09452v6#page=15), the proposed evaluation of (43) and (44) uses $J(499),J(502)$. As printed, with $\epsilon=10^{-5}$, $\kappa_2=.9607$ and $\gamma_2=e^{.2}<2$, the summand

```math
\frac{8e}{6}\left(\frac{\kappa_2}{\kappa_2+(\gamma_2+\kappa_2)\epsilon}\right)^{j-2}
```

alone is above 3 at both $j$. Indeed the parenthesis exceeds $1-1/30000$ and the exponent is at most 500. Use Bernoulli's inequality and $e>5/2$. The value for $\gamma_2$ here is from the remark on p. 16. Taking 1 as in the formula of Lemma 9 also gives the same obstruction. Thus those particular geometric tails do not give finite bounds. This observation concerns the printed evaluation. It does not establish that any entry in Table 1 is false. We will not need the table, the individual numerical induction factors or the claimed tail estimates. We use the idea of a decaying envelope as in (7), with a single contraction on the two total errors.

## Claim

Fix a subset of primes and independent indicators of respective probabilities $0\le g(p)<1$, taking zero off that subset. Write $V(z)=\prod_{p<z}(1-g(p))$ for $z>1$. Assume for all subintervals of the range through $z$ that

```math
\frac{V(u)}{V(y)}\le K\frac{\log y}{\log u}
 \qquad(1<u\le y\le z),\qquad K=1+10^{-15}.                    \tag{L1}
```

Use decreasing prime lists $z>p_1>\cdots>p_j$ with sign $(-1)^j$ for length $j$, keeping the empty list. For the upper weight require
$p_1\cdots p_{i-1}p_i^3<D$ at every odd index and for the lower weight at every even index. A retained term multiplies the indicators at all its primes. Denote these random sums by $U,L$. Put $s=\log D/\log z$, and let $F,f$ be as in [equation (8)](https://arxiv.org/pdf/2207.09452v6#page=5). Then

```math
\mathbb E U/V(z)\le F(s)+10^{-8}\quad(s\ge1),\qquad
 \mathbb E L/V(z)\ge f(s)-10^{-8}\quad(s\ge2).                    \tag{L2}
```

In particular the allowances $1.1\cdot10^{-8}$ used earlier work.

## Continuous comparison

Use the decreasing envelope

```math
h(s)=\begin{cases}e^{-2}&1\le s\le2,\\ e^{-s}&2\le s\le3,\\
                  3e^{-s}/s&s\ge3.\end{cases}
```

For the upper side take $r=\max(3,s)$, for the lower side $r=s$. In their respective domains we have

```math
\frac1s\int_r^\infty h(t-1)\,dt\le .99h(s),
 \qquad \frac rs h(r-1)\le4h(s).                                \tag{L3}
```

In fact $\int_2^\infty h(y)\,dy\le e^{-2}-e^{-4}/4$, saving at least one quarter of the tail from 4. On $s\ge3$ use $h(y)\le e^{-y}$ for $y\ge2$ to get an integral ratio at most $e/3<.99$. For $r=3,\ 1\le s\le3$, use $s h(s)\ge e^{-2}$. For $r=s,\ 2\le s\le3$, the ratio is at most
$(4-s-e^{-2}/4)e^{s-2}/s$.
This decreases since for $b=4-e^{-2}/4<4$, $s(b-s)\le b^2/4<b$, and its value at 2 is $1-e^{-2}/8<.99$. The point evaluation in (L3) follows on the same intervals. In particular $h(s-1)/h(s)\le4e/3<4$ for $s\ge3$, and $3h(2)/(s h(s))\le3$ on $[1,3]$. These estimates use $5/2<e<11/4$.

Define $a$ on $[1,\infty)$, $b$ on $[2,\infty)$ by

```math
a(s)=\frac{r}{s}-1+\frac1s\int_r^\infty b(t-1)\,dt,\quad r=\max(3,s),
 \qquad
 b(s)=\frac1s\int_s^\infty a(t-1)\,dt.                           \tag{L4}
```

Iterate from zero. Each pair is nonnegative, continuous and decreasing in the weak sense. In the maximum of the two supremum norms after division by $h$, (L3) makes the linear part a contraction of factor .99. The inhomogeneous term has norm at most 20, by splitting at 2 and 3. Hence the solution has the same positivity and monotonicity, and both functions are at most $2000h$.

Set $F=1+a,\ f=1-b$, provisionally defining $f=0$ on $[1,2)$. Then $sF(s)=A$ is constant through 3. Differentiating (L4) gives
$(sF)'=f(s-1),\ (sf)'=F(s-1)$ for $s>2$ away from the junction. There is no jump of $f$ at 2. To see this put
$H(u)=(u+1)(F-f)(u+1)$ for $u\ge0$.
It equals $A$ before 1, decays exponentially at infinity, and satisfies $uH'(u)=-H(u-1)$ on $u>1$ apart from the junction. Thus
$uH(u)-\int_{u-1}^uH(t)\,dt$
is constant on $(1,\infty)$ and tends to zero. Taking $u\downarrow1$ proves the assertion.

For clarity on normalization put $G(u)=(u+1)(F+f)(u+1)/A$. Then $G=1$ on $[0,1]$, $uG'(u)=G(u-1)$ thereafter and $G(u)\sim2u/A$. For $t>0$ its Laplace transform $g_0(t)$ satisfies

```math
-(t g_0(t))'=e^{-t}g_0(t),\qquad
 t g_0(t)=\exp\left(\int_t^\infty e^{-y}\,\frac{dy}{y}\right).
```

Use integration by parts and $tg_0(t)\to1$ at infinity. As $t\downarrow0$, $t^2g_0(t)\to2/A$ by the linear growth and asymptotic. Also $\int_t^\infty e^{-y}dy/y+\log t\to\Gamma'(1)=-\gamma$, by integration by parts and the usual Euler constant identity. Thus $A=2e^\gamma$. We have exactly the normalization and differential equations of (8), with uniqueness by successive intervals. This also proves $f\le1$ and $0\le F-f\le 2e^\gamma/s$ on $s\ge2$, the latter by the preceding moving integral identity for $H$ and positivity.

## Discrete errors

Let $T_+=\mathbb E U-V(z),\ T_-=V(z)-\mathbb E L$. The inclusion-exclusion tree groups discarded terms by their first failed prefix. Summing its whole remaining subtree leaves the product of hit indicators times the indicator of avoiding every smaller prime, with negative sign at odd failure and positive sign at even failure. This proves the pointwise bounds and gives two **positive** errors. With $y=D^{1/r}\le z$, exactly

```math
T_\pm(D,z)=V(y)-V(z)+\sum_{p<y} g(p)T_\mp(D/p,p).                 \tag{L5}
```

The immediate failure term is present only on the upper side with $s<3$. It telescopes by $V(p)-V(p^+)=g(p)V(p)$, where $p^+$ means just to the right. In the sum the new parameter is $\log D/\log p-1$, in the opposite domain. This is why an odd prefix at **equality** must be included in the immediate failure, and the summation is strict.

For a nonnegative decreasing continuous $q$ of the form used below we have

```math
\sum_{p<y}g(p)\frac{V(p)}{V(y)}
                  q\left(\frac{\log D}{\log p}-1\right)
 \le (K-1)q(r-1)+\frac K r\int_r^\infty q(t-1)\,dt.                \tag{L6}
```

Indeed the mass of the argument before subtracting one, through $t\ge r$, is
$V(D^{1/t})/V(y)-1\le Kt/r-1$. The majorant is the cumulative mass of the atom and the constant density on the right, so the inequality follows by integrating the superlevel sets.

Induct on the number of available primes. Normalize by $V(z)$. The proposed bounds on $T_+,T_-$ are $a(s)+E h(s), b(s)+E h(s)$, respectively, $E=10^{-8}$. They hold with no primes. Insert the opposite bound $q$ from induction into (L5) and use (L6), $V(y)/V(z)\le Kr/s$. Subtract the corresponding continuous expression in (L4). After division by $h(s)$, the excess is at most

```math
81(K-1)+4K(K-1)(2000+E)+.99\big((K^2-1)2000+K^2 E\big)< E.        \tag{L7}
```

The first term is zero unless $s<3$ on the upper side, where $r/s\le3,\ h(s)\ge e^{-3}$. The second is the atom and the third is the integral in (L3). This proves the induction and (L2) since $h(s)\le1$.

## Applicability at the two cutoffs

In every use here the probabilities above $Z=2^{k^{3/2}}$ are $1/(p-1)$ or $1/(p-k+1)$, with the appropriate ranges and an optional removed prime. By the product calculation in [Price](Price.md), for $u\ge Z$ the multiplicative excess is at most $10/\log^2 u+20k/u<10^{-15}$. This argument uses only [Rosser and Schoenfeld (3.25)–(3.26)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) and the summable changes to the individual factors. Omitting any prime decreases the ratio and taking $u<Z$ only enlarges the permitted bound. Thus (L1) holds on all required subintervals. The short parameter is $4\cdot10^6$. The bound on $F-f$ above and $e^\gamma<2$ give $F(4\cdot10^6)\le1+10^{-6}$. The long parameters and the shortening at positive coefficients use exactly the curves already specified. No new arithmetic error, extra divisor support or change in the table of signed coefficients is needed.

For two separate numerical checks see [SieveCosts](sieve/SieveCosts.lean) and its kernel reports. The lemmas prove (L7) under the displayed component bounds and the obstruction to the printed tails under the elementary bounds on the two exponentials. They do not prove (L1), (L3)–(L6) or the identification of the curves.
