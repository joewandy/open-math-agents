# An exact grid of reciprocal subset sums

This note gives a direct paper proof of the central range of
[Liu and Sawhney, Proposition 5.2](https://arxiv.org/pdf/2404.07113v1#page=16)
needed in [the local argument](local.md) and the completion.
The method is theirs. Fixing the lower endpoint as a fraction of the upper
one and keeping the target away from either end of the mass range simplify
several estimates. The proof below includes the sieve and concentration
bounds it uses. It gives no explicit onset, Lean verification or claim of
novelty.

## Statement

Fix $0<a<1$, let $N$ be a sufficiently large integer in terms of $a$,
and put

```math
L=\log N,\quad \ell=\log L,\quad
 S=\lfloor N\exp(-3L^{9/10})\rfloor,\quad \eta=L^{-1/8}.
```

All logarithms are natural. For a finite set of positive integers write
$R(A)=\sum_{n\in A}1/n$, $A_q=\{n\in A:q\mid n\}$. Let
$\mathcal Q$ contain exactly the prime powers $q=p^j,\ j\ge1$, dividing
at least one member of $A$, including the smaller powers of each prime.
Suppose $A\subseteq[aN,N]\cap\mathbb Z$ satisfies

* $|A|>N^{0.95}$,
* $q\le S$ and $qR(A_q)\ge\eta$ for every $q\in\mathcal Q$,
* $\Omega(n)\le5\ell$ for every $n\in A$, counting factors with multiplicity.

**Claim.** Put $Q=\operatorname{lcm}(A)$. For every integer $x$ with

```math
\frac{R(A)}3\le\frac{x}{Q}\le\frac{2R(A)}3
```

there is a subset $B\subseteq A$ with $R(B)=x/Q$.

The proof chooses each element independently so the mean sum is exactly
the target. Orthogonality detects equality modulo one. The main work is
to bound the noncentral Fourier frequencies. If a frequency incurs too
little decay on a given set $A_q$, most of its reciprocal mass comes from
integers with a multiple very near the frequency. We find a single nearby
integer divisible by all such $q$. This restricts how many frequencies
can have little decay. Finally a concentration estimate upgrades the
modular equality to equality in the rationals.

## Two elementary estimates

Here and below $p$ denotes a prime. We use

```math
\psi(X)=\sum_{p^j\le X,\ j\ge1}\log p=O(X),\qquad
 \sum_{p\le X}\frac{\log p}{p}=\log X+O(1),\qquad
 \sum_{p\le X}\frac1p=\log\log X+c+O(1/\log X).                    \tag{1}
```

For completeness, $\psi(2m)-\psi(m)\le\log\binom{2m}{m}\le2m\log2$
for integral $m\ge1$. In the factorial valuation formula each prime
power in that interval contributes one copy of its prime's logarithm
and the other terms are nonnegative. Sum at successive powers of two
and use monotonicity. In

```math
\log(\lfloor X\rfloor!)=\sum_{p^j\le X}\lfloor X/p^j\rfloor\log p
```

removing the floors on the right costs $O(X)$. The left side is
$X\log X+O(X)$ by integration. The terms $j\ge2$ in
$\sum_{p^j\le X}(\log p)/p^j$ are bounded by
$\sum_{n\ge2}(\log n)/(n(n-1))<\infty$, proving the second estimate.
Partial summation against $1/\log t$ gives the third, since the
integral of the bounded error against $1/(t\log^2 t)$ has tail
$O(1/\log X)$. In particular
$\prod_{p\le X}(1-1/p)^{-1}\asymp\log X$ by taking logarithms.

We need a one-dimensional upper sieve. Uniformly for any set $\mathcal P$
of primes at most $X^{1/100}$, the number of positive integers $m\le X$
avoiding all primes in $\mathcal P$ is

```math
O\left(X\prod_{p\in\mathcal P}(1-1/p)\right).                    \tag{2}
```

Here is the squared-weight argument. Let $\Delta=X^{1/10}$, and in the
following finite sums use squarefree products of primes in $\mathcal P$
up to $\Delta$, including 1. Write $\varphi$ for Euler's totient and
$\mu$ for the Möbius function. Set

```math
G=\sum_b\frac1{\varphi(b)},\qquad
 \lambda_d=\frac dG\sum_{b:\,d\mid b}
       \frac{\mu(b/d)\mu(b)}{\varphi(b)}.
```

Then $\lambda_1=1$, $|\lambda_d|\le d$, and Möbius inversion gives
$\sum_{d:\,b\mid d}\lambda_d/d=\mu(b)/(G\varphi(b))$.
Each avoiding integer has only $d=1$ in its divisor sum. Thus the
count is bounded by $\sum_{m\le X}(\sum_{d\mid m}\lambda_d)^2$.
Expanding gives

```math
X\sum_{d,f}\frac{\lambda_d\lambda_f}{\operatorname{lcm}(d,f)}
     +O(\Delta^4)=\frac XG+O(\Delta^4).
```

Indeed the error is bounded by $(\sum_{d\le\Delta} d)^2$, and expanding
$\gcd(d,f)=\sum_{b\mid d,\,b\mid f}\varphi(b)$ turns the main coefficient
into $\sum_b\varphi(b)(\sum_{d:\,b\mid d}\lambda_d/d)^2=1/G$.

Without the cutoff on products, the sum of the weights $1/\varphi(b)$
is $\prod_{p\in\mathcal P}(1-1/p)^{-1}$. In the probability distribution
proportional to these weights, a prime $p\in\mathcal P$ occurs with
probability $1/p$. The expectation of $\log b$ is at most
$(\log X)/100+O(1)$ by (1). Markov's inequality therefore retains at least
half the weight at $b\le\Delta$ for large $X$. The error $O(X^{2/5})$
is absorbed since the product in (2) is $\gg1/\log X$ by (1).
In particular the avoiding integers in $[aX,X]$ have reciprocal sum at most

```math
C_a\exp\left(-\sum_{p\in\mathcal P}\frac1p\right)                 \tag{3}
```

for a constant depending only on $a$, since each reciprocal is at most
$1/(aX)$ there and $1-1/p\le\exp(-1/p)$.

## Detecting the target modulo one

Put $\tau=x/(QR(A))\in[1/3,2/3]$ and take independent Bernoulli
variables $\xi_n$ with success probability $\tau$, one per $n\in A$.
Then

```math
Y_0=\sum_{n\in A}\frac{\xi_n-\tau}{n}
     =\sum_{n\in A}\frac{\xi_n}{n}-\frac{x}{Q}
```

has mean zero and $QY_0$ is integral. With $e(u)=\exp(2\pi i u)$, put
$f(u)=\mathbb E e((\xi_n-\tau)u)$, independent of the choice of $n$.
Orthogonality gives

```math
\Pr(Y_0\in\mathbb Z)=
 \frac1Q\sum_{-Q/2<h\le Q/2}
       \operatorname{Re}\prod_{n\in A} f(h/n),                    \tag{4}
```

summing over integers. Write $\|u\|$ for the distance to the nearest
integer. Uniformly in $\tau$ in this range,

```math
|f(u)|^2=1-4\tau(1-\tau)\sin^2(\pi u),\qquad
 |f(u)|\le\exp(-c_1\|u\|^2)                                       \tag{5}
```

for an absolute $c_1>0$, using $|\sin(\pi u)|\ge2\|u\|$.

For $|h|\le N^{3/5}$, all $h/n$ tend uniformly to zero.
Taylor expansion gives $f(u)=1-2\pi^2\tau(1-\tau)u^2+O(|u|^3)$.
In particular its argument near zero is $O(|u|^3)$. The arguments
in the product sum to $O_a(N(N^{3/5}/N)^3)=O_a(N^{-1/5})$.
Every such summand has nonnegative real part and the $h=0$ term is 1.
For $N^{3/5}<|h|\le aN/2$, (5) bounds each product by

```math
\exp(-c_1|A|h^2/N^2)\le\exp(-c_1 N^{3/20}).
```

There are only $O(N)$ of these terms. Thus the sum before division by
$Q$ over $|h|\le aN/2$ is at least $1-o(1)$.

## Decay at the remaining frequencies

Fix $h$ in (4) with $|h|>aN/2$. For each $n$, let $h_n$ be the
representative of $h\bmod n$ in $(-n/2,n/2]$. Set

```math
V=L^{9/10},\qquad K=N\exp(-V),\qquad B_0=\exp(2V)L^2.
```

Call $q\in\mathcal Q$ good at $h$ if fewer than $B_0$ elements
$n\in A_q$ have $|h_n|\ge K/2$. Let $s$ count the other prime powers in $\mathcal Q$.
Since each $n$ belongs to $\Omega(n)\le5\ell$ of the sets $A_q$, at
least $sB_0/(5\ell)$ different $n$'s have $|h_n|\ge K/2$.
For such an $n$, $\|h/n\|=|h_n|/n\ge K/(2N)$, so (5) gives

```math
\left|\prod_{n\in A}f(h/n)\right|
 \le\exp\left(-\frac{c_1sL^2}{20\ell}\right)\le N^{-10s}           \tag{6}
```

for large $N$. To sum this, we prove that the open interval

```math
I_h=(h-K/2,h+K/2)
```

contains a common multiple of all the good prime powers.

### Finding a nearby multiple for each good prime power

Fix a good $q$ and put $T_q=\{n\in A_q: |h_n|<K/2\}$.
The restriction $q\le S$ gives

```math
qR(T_q)\ge\eta-\frac{qB_0}{aN}
       \ge\eta-a^{-1}L^2\exp(-V)\ge\eta/2.                         \tag{7}
```

Consider the distinct integers $m=n/q$ with $n\in T_q$.
They lie in $[aX_q,X_q]$ where $X_q=N/q\ge\exp(3V)$, and their
reciprocal sum is exactly $qR(T_q)$. Choose

```math
H=\exp(L^{19/25}),\qquad Y=\exp(V/(10\ell)).
```

Eventually $2<H<Y\le X_q^{1/100}$. By (1) and (3) the total reciprocal
mass of integers in $[aX_q,X_q]$ with no prime factor in $[H,Y]$ is

```math
O_a\left(\frac{\log H}{\log Y}\right)
     =O_a(\ell L^{-7/50})=o(\eta).
```

Keep only the $m$'s with such a factor. The test is on $m=n/q$
itself, so this factor is still present after division by $q$.

Group the retained integers according to

```math
d=d(m)=\prod_{\substack{p\mid m\\p>Y}}p^{v_p(m)},
```

where $v_p(m)$ is the exponent of $p$ in $m$. Every $m/d$ is
at least $H$ and at most $Y^{5\ell}=\exp(V/2)$. In particular

```math
qd\ge aN\exp(-V/2)>K.
```

For a nonempty group write $E_d=\{m/d:d(m)=d\}$ using only the
retained $m$'s. By (1) the sum of $1/d$ over the groups is bounded by

```math
\prod_{Y<p\le N}(1-1/p)^{-1}\ll L/\log Y=10L^{1/10}\ell.
```

By (7), $\sum_d R(E_d)/d\ge\eta/3$ for large $N$. Hence some group
has

```math
R(E_d)\gg_a L^{-9/40}/\ell.                                      \tag{8}
```

Fix such a group for $q$, writing $E(q)=E_d$ and $X=N/(qd)$.
Its elements lie in $[aX,X]$ with $X\ge H$. For each $n=qdm'$
with $m'\in E(q)$, the integer $h-h_n$ is in $I_h$ and divisible
by $n$. Since $I_h$ has length $K<qd$, these integers are all
equal to one integer $z_q$. In particular $q\mid z_q$, and every
member of $E(q)$ divides $z_q$.

### Showing that the nearby multiples agree

Use the same prime band for every $q$,

```math
\mathcal P_*=\{p:L^2<p\le\exp(L^{37/50})\}.
```

Since $X\ge\exp(L^{19/25})$, all these primes are at most $X^{1/100}$
eventually. By (1) their reciprocal sum is
$(37/50)\ell+O(\log\ell)$. For each good $q$, let
$\mathcal P_q$ consist of the primes of this band dividing no element
of $E(q)$. Applying (3) with this set of primes and comparing with (8)
gives

```math
\sum_{p\in\mathcal P_q}\frac1p
 \le (9/40)\ell+\log\ell+O_a(1).
```

For any two good powers $q,q'$, the remaining band
$\mathcal P_*\setminus(\mathcal P_q\cup\mathcal P_{q'})$ therefore
has reciprocal sum at least

```math
(37/50-2\cdot9/40)\ell-O_a(\log\ell)>1
```

eventually. Each remaining prime divides both $z_q$ and $z_{q'}$.
There are more than $L^2$ such primes, each greater than $L^2$, so
their product exceeds $(L^2)^{L^2}>N$. It divides $z_q-z_{q'}$, whose absolute
value is less than $K<N$. Thus $z_q=z_{q'}$. This proves the common
multiple assertion when there is a good power. With none, one may take
$h$ itself.

### Counting frequencies

Let $D$ be the lcm of the good powers, using $D=1$ for the empty
set. Then $D\mid Q$ and $Q/D\le\prod_{q\text{ not good}}q\le N^s$.
If $s=0$, the common multiple is a multiple of $Q$ at distance
less than $K/2$ from $h$. This is impossible since $h$ is centered
modulo $Q$ and $|h|>aN/2>K/2$.
For a fixed choice of $s\ge1$ powers that are not good, there are
at most $(K+1)Q/D$ possible frequencies in the centered period.
Indeed $h$ must differ from a multiple of $D$ by one of at most
$K+1$ integers, and each class modulo $D$ occurs $Q/D$ times.
Since $|\mathcal Q|\le N$, there are at most $N^s$ choices.
By (6) the sum of the absolute values of all remaining terms of (4)
before division by $Q$ is bounded by

```math
\sum_{s\ge1} N^s(2N)N^sN^{-10s}=O(N^{-7}).
```

In particular $\Pr(Y_0\in\mathbb Z)\ge1/(2Q)$ for large $N$.

## Exact equality

For a centered random variable $W$ supported in an interval of length
$b$, the function $g(t)=\log\mathbb E\exp(tW)$ has
$g(0)=g'(0)=0$, and $g''(t)$ is the variance in the probability
measure tilted by $\exp(tW)$. That variance is at most $b^2/4$,
by bounding squared distance to the interval midpoint. Thus
$g(t)\le t^2b^2/8$. Apply this independently to the summands of $Y_0$
with $b=1/n$. Exponential Markov bounds for both signs with
$t=4/\sum_{n\in A}n^{-2}$ give

```math
\Pr(|Y_0|\ge1)
 \le 2\exp\left(-2\Big/\sum_{n\in A} n^{-2}\right)
 \le 2\exp(-2a^2N).
```

All prime powers in $Q$ are at most $S$, so
$\log Q\le\psi(S)=O(S)=o(N)$ by (1). The last probability is less
than $1/(2Q)$ eventually. Positive probability remains for $Y_0=0$,
which proves the claim by taking $B=\{n\in A:\xi_n=1\}$.

## Scope and references

The proof follows [Liu and Sawhney, *On further questions regarding unit
fractions*, §§3 and 5](https://arxiv.org/pdf/2404.07113v1#page=15)
([journal article](https://doi.org/10.1093/imrn/rnaf382)).
The [reading notes on Lemma 5.1](https://erdosproblems.ai/wiki/library/unit_fractions/liu_2024_further_questions_regarding_unit_fractions/lemma_5_1)
and [on Proposition 5.2](https://erdosproblems.ai/wiki/library/unit_fractions/liu_2024_further_questions_regarding_unit_fractions/proposition_5_2)
identify issues in the printed preprint argument. The direct proof above
uses absolute values of centered residues and takes prime exponents in
the quotient $n/q$. The fixed proportional interval allows (3) and
(8) to be compared without a dyadic selection. The estimate (5) only
uses probabilities in $[1/3,2/3]$. This establishes the stated
specialization on paper. The wider parameter ranges of the original
proposition and any revisions in the journal version are outside this
check.
