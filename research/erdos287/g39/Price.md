# One progression suffices

> In the G41 argument, use [the direct sieve estimate](./Sieve.md) for the expectation bounds and [the marked corrections](./marks/Review.md). The historical constants in this note apply to their own parameters.

This verifies the numerical step (1) of [Setup](Setup.md) from (3) and (6). The class of $n$ has $N_0=\eta X/W$ as its continuous mass. The estimates are relative to this **one** class. They do not compare the distribution of one class against another.

## A nonnegative weight

Set $\ell=\log k\in(1664,1666),\ h=.00943 V/(k\ell),\ Y_0=10^{-13}V,\ y(m)=1_{\log m\le Y_0}/(1+\log(m)/h)$. Over all integers coprime to $W'$ put

```math
I=\sum y(m)^2/m,\quad J_1=\sum y(m)/m,\quad
 M_d=I^{k-d}J_1^{2d},\quad T=kJ_1^2/(wVI).
```

Use rows of $k$ positive integers $m_i$ whose product is squarefree, coprime to $W'$ and at most $X^{.0095}$. Define the finite polynomial and brackets by

```math
P(n)=\sum_{\rm rows}\prod_i
      \left(y(m_i)\prod_{p\mid m_i}(1/p-1_{p\mid T_i(n)})\right),
 \qquad [H]=\frac{\sum_n H(n)}{N_0 I^k},\qquad
 \omega_n=P(n)^2/(N_0 I^k).
```

For a set of $d\le2$ marked labels $J_0$ replace their divisibility indicators in $P$ by zero to obtain $P_{J_0}$. This gives exactly $P$ if all marked forms are prime at $n$, since each exceeds all primes in the polynomial.

In the independent model take the residues at each prime $p>Z$ outside the wheel $W'$ uniformly avoiding the $d$ specified roots. An ordinary label has probability $1/(p-d)$, with the labels mutually exclusive at that prime. We claim

```math
\left|\mathbb E_{J_0}P_{J_0}^2/M_d-1\right|<10^{-8},
 \qquad I,J_1>1,\quad T>15.                                       \tag{15}
```

First, for $t\ge0$ the harmonic mass through $\log m\le t,\ (m,W')=1$ differs from $w't$ by at most
$\sum_{a\mid W'}(1+\log a)/a\le k^4$.
Use inclusion-exclusion, the elementary harmonic bounds, $1/w'\le5\log Z$ by Rosser–Schoenfeld Theorem 7, and $\sum_{p\mid W'}(\log p)/p\le2\log Z+1$ by the factorial bound. Thus by monotonicity

```math
|I-w'hY_0/(Y_0+h)|\le k^4,\qquad |J_1-w'h\log(1+Y_0/h)|\le k^4 .
```

The inequalities $h/Y_0,k^4/(w'h)<10^{-20}$ and
$\ell-19<\log(1+Y_0/h)<\ell+\log\ell<1.005\ell$
follow from the stated range of $\ell$ and the scale bound in Setup. For the first logarithmic comparison use $2.718^{19}10^{-13}1664>.00943$. In particular $|I/(w'h)-1|<10^{-10}$ and

```math
T\ge .00943(1-10^{-10})(\ell-19.001)^2/((1+10^{-10})\ell)>15
```

since $w'/w\ge1-1/(2k)$. We keep the wheel density in $T$, without changing a factor raised to the power $k$.

For a reference square match ordinary assignments between the rows with local weight $1/p$, giving unmatched ordinary factors zero, and give every marked factor $1/p$ per occurrence. Removing squarefreeness, collisions and the product cuts from this reference gives the upper bound $M_d$. For a lower bound draw $k-d$ independent integers of mass $y^2/(mI)$ and $2d$ of mass $y/(mJ_1)$. A squarefree total product below the cutoff gives a valid matched pair. A prime repetition costs at most $(k+3)^2\sum_{m>Z}m^{-2}<10^{-12}$ by monotonicity of $y$, including repetitions within one coordinate. The mean of an ordinary logarithm is at most $hJ_1/I$ and its second moment at most $h^2(w'Y_0+k^4)/I$. Thus the sum of ordinary logs has mean at most $\mu V$ with $\mu=.00943(1.005+.001/\ell)/(1-10^{-10})<.00948$, and variance at most $1.01 k h Y_0$. Chebyshev after allowing $4Y_0$ for the other logs gives error at most
$1.01\cdot .00943\cdot10^{-13}/(\ell(.0095-\mu-4\cdot10^{-13})^2)<1.5\cdot10^{-9}$.

At one prime the unmatched ordinary mean is $1/p-1/(p-d)$. The matched product is $1/p^2+(1-2/p)/(p-d)$, and two different ordinary factors give $1/p^2-2/(p(p-d))$. All entries in the two-row array, including blanks and marked constants, differ from the reference by at most $10/p^2$. Expand by the set of error primes. For these primes delete their assignments from both rows, increasing or preserving the row weights and leaving only nonnegative reference terms at all other primes. The absolute error divided by $M_d$ is at most $\prod_{p>Z}(1+10(k+1)^2/p^2)-1<10^{-9}$. This proves (15).

## Transfer through a single prime

Expand $P_{J_0}^2$ in the ordinary indicators, combining identical hits and discarding conflicting hits. For a specified choice of one ordinary root at every prime of $q$ the coefficient in absolute value is at most

```math
3^{\omega(q)}(1+V)^{2k}\le \tau_2(q)^2(1+V)^{2k}.
```

Each chosen indicator occurs in one or both rows and every other factor pays its reciprocal. Enlarge the residual row sums to the unrestricted harmonic sums. Here $q\le X^{.019}$ is squarefree and coprime to $W'F$. The sum of all absolute terms before combining is at most $X^{.019}(1+V)^{4k}$, since for each row one can multiply by $X^{.0095}/\prod m_i$ and bound the remaining choices by ordinary divisor sums. For $J_0=\varnothing$, counting each progression now gives
$[P^2]\le1.001$
by (15), the total rounding error and $N_0=X/(RW)$.

Write $P_i^*$ for the indicator that $T_i$ is prime. For $J_0=\{i\}$ use $\Lambda(T_i)/V$ first, summing between the two real endpoints at label $i$. The ordinary tests use reduced classes modulo $Fq$. The weighted estimate (3) applies because $Fq\le x^{.02}$ and all multiplicities at fixed $q$ are at most $\tau_2(q)^{J+2}$ times the common factor $(1+V)^{2k}$. The main measure is exactly the independent model with the first root avoided and density
$(x_+-x_-)/(V\varphi(F))=N_0/(wV)$.
Removing higher powers costs at most $100\sqrt{2DX}(1+V)^2 X^{.019}(1+V)^{4k}$ in the unnormalized sum. Since $1\le\log T_i/V\le1+10^{-9}$, we have

```math
.999 T/k\le [P^2P_i^*]\le1.001 T/k .             \tag{16}
```

## An upper price for two primes

Let $J_0=\{i,j\}$. Use both upper prefix weights in (6), also using the odd cubic rule on the short range at level $X^{.000004}$. Call their divisor sums $U_s,U_l$. Each is nonnegative and at least the indicator of no prime in its range. Indeed in the full inclusion-exclusion tree the first failed odd test at a decreasing prime list leaves the negative of the indicator that none of the smaller primes hit, times the indicator of the failed prefix. Removing these subtrees only increases the sum. At two prime hits both upper sums equal one, so pointwise

```math
P^2 P_i^*P_j^*\le P_{J_0}^2\,\Lambda(T_i) U_s(T_j)U_l(T_j)/V .
```

A prime of an ordinary test cannot simultaneously divide the partner, by distinctness of the roots. Thus after dividing the polynomial coefficients by $(1+V)^{2k}$, (6) applies to exactly the remaining terms, including all auxiliary choices. Use both endpoints and sum the dyadic $q$ ranges. The main measure is again $N_0/(wV)$, with each prime $p$ of the partner test having probability $g_p=1/(p-1)$ under avoidance of root $i$. All local joint moments agree, since a tested assignment has probability $1/\varphi(qt)$ on disjoint primes and probability zero on conflicting ones. This identification concerns the main term after the sum. No independence of actual primes is assumed.

The total errors from (3) or (6) here and in (16), apart from the elementary rounding and higher powers already specified, are bounded in either unnormalized sum by
$10^6 V D X(1+V)^{2k}\exp(-V^{.01}/4)$.
This is below $10^{-10}N_0/(wV)^2$, since $\log W<2^{k^{1.6}}, R<V$ and the small-factor comparisons of Characters hold. The elementary rounding and power errors also fit this last allowance. Both comparisons use $M_d>1$.

The short range overlaps the polynomial. Let $\mathcal E=\mathbb E_{J_0} P_{J_0}^2$ from (15). Conditional on the set $H$ of short partner hits, the ordinary indicators must all vanish at each $p\in H$. Elsewhere they have the two-root avoidance law. Under that law the probability of their simultaneous vanishing at $p$ is $1/t_p=1-(k-2)/(p-2)$. By nonnegativity the conditional expectation of the square is at most $\mathcal E\prod_{p\in H} t_p$. Multiplying by the nonnegative upper weight and averaging changes the partner probabilities to

```math
g'_p=t_pg_p/(1-g_p+t_pg_p)=1/(p-k+1).
```

The accompanying product of $1-g_p+t_pg_p$ cancels exactly against the change from $\prod(1-g_p)$ to $\prod(1-g'_p)$. Above the short range the variables are independent of the polynomial because its cutoff $Y_0$ is smaller.

For the resulting independent expectations use the [direct sieve proof](Sieve.md), equations (L1) and (L2). The strict cubic prefix tests here match that proof, including equality at first failure. For any subinterval $[u,z)$ starting at $u\ge Z$ the reciprocal avoidance product for either probability is at most

```math
(\log z/\log u)(1+10/\log^2 u+20k/u).
```

Use [Rosser–Schoenfeld Theorem 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7) with the possible endpoint prime, and sum $4k/p^2$ for the changes in the local log factors. Starting earlier only enlarges the ratio. A removed prime decreases the reciprocal product. The excess fits $K-1=10^{-15}$. At $s=\log D'/\log z\ge2$ the upper expectation divided by the avoidance product is at most $F(s)+10^{-8}$ and the lower expectation divided by the same product is at least $f(s)-10^{-8}$. We retain $1.1\cdot10^{-8}$ as a conservative allowance.

For the short $s=4\cdot10^6$, the upper ratio is below $1+1.1\cdot10^{-6}$. Indeed the lower sieve is at most the no-hit indicator by the even first-failure rule. The direct lower bound gives $f(s)\le1+1.1\cdot10^{-8}$. From (8), $F(s)-f(s)=2e^\gamma\rho(s-1)/s$, where $\rho=1$ on $[0,1]$, $u\rho'(u)=-\rho(u-1)$ above 1. The identity $u\rho(u)=\int_{u-1}^u\rho(t)\,dt$ excludes a first zero, so $0<\rho\le1$. Also $e^\gamma<2$ by the sixth harmonic sum bound. For the long $s=4 b_0\in(2,3)$ use $F(s)=2 e^\gamma/s$. Over both ranges

```math
\prod(1-g_p)=(1+\epsilon_0)4e^{-\gamma}/(wV),
            \qquad |\epsilon_0|<10^{-9},
```

by the same Mertens bounds and the possible omission of a prime larger than $2k$. Thus, using (15) and $M_2/((wV)^2 I^k)=(T/k)^2$,

```math
[P^2P_i^*P_j^*]\le (2/b_0+.0002)(T/k)^2 .
```

For example the error in the price is bounded by multiplying $2/b_0+4(1.1\cdot10^{-8})$ by $(1+1.1\cdot10^{-6})(1+10^{-9})(1+10^{-8})$ and adding $10^{-8}$.

Sum (16) for the diagonal. There are $k(k/4-1)$ ordered distinct pairs inside groups. At $b_0=.540$ their price is below $3.72$; hence their sum is at most $.930T^2$. This is (1). At .553 the price is below 3.62. The latter estimate is unnecessary for the one-pair conclusion. The proof of (1) uses neither a fourth moment nor a uniform distribution over many progressions.
