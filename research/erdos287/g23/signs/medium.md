# An explicit robust bound below the path cutoff

This supplies the shorter rows in the obstruction. It adapts the earlier three-family proof and gives a numerical onset. Use $L=\log N,\ \ell=\log L\ge10^{14}$ and $n_0=\lceil220L\rceil$.

## Parameters at the auxiliary scale

Choose one of the following two rules. The first works throughout. The second improves the eventual order.

1. Use the least index $h$ in the doubling construction with $D_h>1000 n_0$. Set $t=\max(X_h,\lceil100\ell\rceil)$ and $d_0=1$. Take $J=(t/2,t]\cap\mathbb Z$.
2. If $\log\ell\ge300$, take $t=x,\ J=J_0$ from the [fixed support](../abundance/supports.md#the-support-at-the-upper-threshold) applied with maximum $n_0$ and $d_0=\lfloor(\log\log n_0)^{18}\rfloor$.

In both cases $100\ell\le t\le\ell^2,\ 1\le d_0\le\sqrt\ell,\ J\subset(.45t,t]$. These follow from the explicit $39(\log n_0)^{3/2}$ bound in the first case and the formula for $x$ in the second. In the first case $X_h$ is smaller than the stated bound on the doubling cutoff. Put

```math
A=40000Lt,\qquad F_*=A^{16/9}<L^2 .
```

For all primes $r\in(200L,218L]$, with at most $L/(10\ell)$ exceptions, the inverses on $J$ represent every residue modulo $r$ by subset sums after any $d_0$ deletions.
 In the first case the multiplier at length $t$ is divisible by $D_h$ and supported below $r$, so reduce the surviving interval of consecutive numerators. In the second the primes are in the tested range and the exception bound is $n_0/(\log n_0)^{90}$.

## The full claim

Suppose $A\le K<F_*$, and $p\le N$ is an odd prime. Take all even $p$-units in $(.38K,.96K]$. After arbitrary deletions of at most

```math
E(K)=\frac{d_0 L}{\ell}
                    \max\left(1,\frac{K}{10^5 Lt\ell}\right)        \tag{1}
```

of these indices, their inverse subset sums modulo $p$ still cover the field. Indeed if $p\le K/10$, then at least $.19K$ units are initially present and $E(K)<.01K$. Each unit added to the pool enlarges the set of attainable residues by at least one unless that set is already the whole field, by translation.

Take $p>K/10$. Use three disjoint prime bands $R_1,R_2,R_3$ with lower and upper endpoints $200L,206L,212L,218L$, each open on the left and closed on the right. In the first two bands take the indices $rj$ with $j\in J$, and in the third take the products $rs$ with $s\in S=(t/2,t]$ prime. All are distinct. The [prime estimates](../abundance/supports.md) give

```math
5 L/\ell<|R_i|<7L/\ell,\qquad |S|>.4 t/\log t .
```

All primes used are below $p$. First consider the undilated indices and a budget of $d_0 L/\ell$ deletions.

In each of the first two bands discard the exceptional primes and every prime with more than $d_0$ deletions. The remaining primes have product greater than $e^{3L}$. With $D_t=\operatorname{lcm}(1,\ldots,t)$, independently choose at each remaining prime one uniform residue and a fixed representation on its surviving $J$. As in the two large sets, the random sum in one band has $P$ distinct equally likely rational values in $[0,1)$, where $P$ is the product of those primes. Indeed multiplication by $P D_t$ and reduction at each $r$ recovers its chosen residue up to a unit, and each inner mass is below 2. Reducing the sums at $p$, the largest probability of any one value is at most $(P D_t/p+1)/P\le(D_t+1)/p$. Thus in each band the sum of squared absolute values of the Fourier coefficients is at most $D_t+1$.

For the third band put $m=|R_3||S|$, so $m>32d_0 L/\ell$. Each three quarters of the rows have prime product above $p(218L)$, and each half of the columns have prime product above $218L$ since $.2t\log(t/2)/\log t>\log(218L)$. By the rectangular estimate, for each nonzero frequency the sum of squared distances from integers on the surviving cells exceeds $m/(128t^2)>2t$. The latter uses $L=e^\ell$ and $t\le\ell^2$. Fair bits there give absolute Fourier coefficients less than $e^{-4t}$. Take the three choices independently. By Cauchy–Schwarz the sum of absolute values at nonzero frequencies is at most $(D_t+1)e^{-4t}<1$, as $D_t\le4^t$. Fourier inversion proves the claim on this union.

## Counting dilations

Write $X=K/(455Lt)$. For every integer $.962 X<\lambda\le X$ multiply the union by $2\lambda$. The result consists of even indices in $(.38K,.96K]$, since $.962\cdot180/455>.38$ and $436/455<.96$. The common multiple is a unit at $p$. There is at least one choice since $X\ge40000/455$. Thus we are done whenever the maximum in (1) equals one.

Otherwise $X>10^5\ell/455$, so $\log X>37.6$. Use only primes $\lambda$ in that interval. The Chebyshev bound yields at least $.011X/\log X$ choices, since

```math
.038-\frac1{2\log X}
                   -\frac{.962}{2\log(.962 X)}>.011.
```

Each deleted index belongs to at most $2.01\ell/\log X$ of these choices by bounding its number of distinct prime divisors in this range using $K<L^2$. Thus at least one choice loses at most $d_0 L/\ell$ indices because $2.01\cdot455/10^5<.011$. This proves (1). The bound is a sufficient allowance only.
