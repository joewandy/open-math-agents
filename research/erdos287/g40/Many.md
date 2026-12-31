# When one prime row meets many others

This is the explicit form of the two counting arguments in [the earlier asymptotic reduction](../notes/sparse.md#a-bound-for-rows-that-touch-too-many-short-rows). It is used in [selecting the rows](Core.md). All logarithms are natural unless a base is shown. Let $L=\log N,\ \ell=\log L,\ \log\ell\ge300$. Put

```math
s=\lfloor\log_2 N\rfloor,\quad u=\lfloor\log_2 s\rfloor,\quad
 A_0=s u^3,\quad C=10^7,\quad R=s^C,\quad D=10^{20}.
```

In particular $L<s<1.45L,\ \ell<u<1.45\ell,\ L\ell^3<A_0<L\ell^4,\ L^C<R<L^{2C}$. For a prime $q>N^{.501}$ the weight of its row is $K_q=N/q$. Count the distinct positive indices $j\le K_q$ with

```math
qj+\sigma=hr,\qquad \sigma=\pm1,\quad
              1\le h\le H,\quad r>N/H\text{ prime}.
```

The sign and witness may depend on the index. Each of the following sets of rows has total weight below $N/L^{20}$.

1. $A_0\le K_q\le L^D,\ H=R$, with at least $K_q/(10\ell^6)$ such indices.
2. $L\le K_q<A_0,\ H=A_0$, with at least $\ell^{15}$ such indices.

## An upper sieve with constants

Use a block $k\le K_q<1.1k$ starting in the indicated range. Write $b=k/(10\ell^6),\ t=32$ in the first case and $b=\ell^{15},\ t=\lceil10\ell/\log\ell\rceil$ in the second. In either case $b\ge2t,\ n=t+1\le\ell$. Each counted row contributes at least $(b/2)^t$ ordered witnesses at distinct indices.

Fix the indices, signs, cofactors and a compatible unit class $a$ modulo $F=[h_1,\ldots,h_t]$, the least common multiple. All candidate primes are larger than $F$. Write $q=Fv+a$. Sieve the integral forms

```math
Fv+a,\qquad ((Fv+a)j_i+\sigma_i)/h_i .
```

At every prime $w>L^2$ outside the divisors of

```math
F\prod_i j_i\prod_{i<i'} |j_i\sigma_{i'}-j_{i'}\sigma_i|
```

there are exactly $n$ distinct excluded roots. The displayed integer is positive by distinctness. Its logarithm is less than $10D\ell^3<L$. Use such primes up to $Z=N^{1/10}$. All required prime values exceed $Z$.

For clarity the square sieve bound used here follows by linear algebra. For squarefree products $d\le Z$ of the sieving primes, including one, put $g(w)=n/w,\ f(w)=g(w)/(1-g(w))$, extended multiplicatively, and $G=\sum_{d\le Z}f(d)$ over this support. We claim the count is at most

```math
\frac{N}{k F G}+Z^4 .                    \tag{1}
```

Indeed majorize by the square of the sum of coefficients $\lambda_d$ for which every prime in $d$ hits an excluded root, with $\lambda_1=1$. Take

```math
\lambda_d=\frac{\mu(d)}{G}\prod_{w\mid d}(1-g(w))^{-1}
          \sum_{l\le Z/d,\ (l,d)=1} f(l)
```

on the same support. These have magnitude at most one, by expanding the product as a sum on divisors of $d$ and comparing with $G$. The mean form is

```math
\sum_{d,e}\lambda_d\lambda_e g([d,e])
 =\sum_a\frac1{f(a)}\left(\sum_{a\mid d}\lambda_d g(d)\right)^2=1/G.
```

The first identity expands $1/g((d,e))$ and the inner sum is $\mu(a) f(a)/G$ by divisor inversion. The variable $v$ is in an interval of length at most $N/(kF)$. Rounding costs at most $[d,e]\le Z^2$ per pair by the Chinese remainder theorem. This proves (1).

For $Y=N^{1/(10^4 n)}$, normalize the product $\prod_{w\le Y}(1+f(w))$ over the sieving primes. This chooses primes independently with probabilities $n/w$, so the mean log of the product chosen is below $3n\log Y$ by partial summation from $\vartheta(v)\le 2v$. More than half the weight lies below $Z$. Also

```math
\sum_{\text{sieving } w\le Y}1/w\ \ge\ \log\log Y-1-3\log\ell-1 .
```

For the first two terms expand the full Euler product through $Y$, which dominates the harmonic sum through $Y$, and bound the log terms of order two and above by $\sum_{j\ge2}1/(j(j-1))=1$. Primes through $L^2$ cost at most $e\log\zeta(1+1/(2\ell))\le e\log(1+2\ell)\le3\log\ell$. Larger divisors of the displayed integer cost below one. Hence

```math
G\ge\tfrac12 \exp(n(\log\log Y-2-3\log\ell))
                \ge (L/\ell^6)^n .
```

Here $\log\log Y=\ell-\log(10^4 n)$, and $\log\ell\ge300$. This estimate uses no lower bound for the count of prime tuples.

## Summation

The $Z^4$ term summed over at most $(4kH^2)^t$ choices and multiplied by $1.1k$ costs below $N^{.6}$ per block, even before division. Indeed the additional logarithm is below $10D\ell^2<.2L$.

For fixed $t=32$, each list of $j_i,h_i,\sigma_i$ allows at most one class $a\bmod F$, since $(j_i,h_i)=1$ is necessary. The sum of $1/F$ over cofactor tuples is at most

```math
\sum_{F\le H^t}\frac{\tau(F)^t}{F}
       \le (1+t\log H)^{2^t}<L.
```

Here $\tau^t\le\tau_{2^t}$ follows by recording a tuple of divisors of a prime power by how many exponent levels have each of the $2^t$ membership patterns, then multiplying over primes. The last inequality uses $2^{32}\log(1+64C\ell)<\ell$. Thus the main weight in the block is at most

```math
2N(\ell^6/L)^{33}(8k/b)^{32}L<N/L^{29}.
```

For growing $t$, sum instead over at most $F$ classes first. With a class fixed each sign has at most $2k/h_i+1$ possibilities for its index. The main weight is at most

```math
2N(\ell^6/L)
       \left(\frac{4\ell^6(2k(1+\log H)+H)}{Lb}\right)^t<N/L^{29}.
```

Indeed $k\le H\le L\ell^4$ and the bracket is below $\ell^{-3}$. There are fewer than $20L$ blocks with ratio $1.1$ in either range. This proves the two bounds.

## Larger rows

For $K_q\ge L^D$ the number of contacts with $H=R$ is below $10^{-6}K_q$ in **each** row. Fix $h\le R$ and a sign. Write $j$ in its one class modulo $h$ and put $X=K_q/h$. The expression for the prime then has slope $q$ and one excluded root per prime through $Z=X^{1/10}$, since $q>K_q$ and $r>N/R>Z$. Apply (1) with interval length $X$, all these primes and one root. Here

```math
G=\sum_{d\le Z}\mu^2(d)/\varphi(d)\ge\sum_{a\le Z}1/a\ge\log Z
```

by grouping integers by their radicals and including all powers of the selected primes. Thus the count is at most $100 X/\log X$ including the rounding error. Both signs and all $h$ cost at most
$200K_q(1+\log R)/(\log K_q-\log R)<10^{-6}K_q$.
