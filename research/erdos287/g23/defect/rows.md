# A rectangular set of cofactors on every sufficiently long row

Let $L=\log N\ge4800,\ \ell=\log L,\ K=5\cdot10^{11}L\ell^6$ and take a prime
$\sqrt N<p\le N/K$. Write $k=N/p$. There is a set $J_p$ of at most $2UV$ multiples $pj$ in $(.5N,.90N]$, each divisible by $\Delta$, with the property below. Use

```math
U=10^7L\ell^3,\quad V=128\ell,\quad R=1.2U,\quad T=1.25V,\quad
 \Delta=2^{\lceil\log_2(16\ell^2)\rceil}.
```

**After arbitrary erasure of at most one thirty-second of this set, every residue modulo $p$ is a sum of some of the remaining $1/j$ modulo $p$.** All subsets including the empty subset are allowed. Thus a set containing $J_p$ can be corrected on this prime by deleting a subset of the available sites. We adapt the earlier prime overlap argument, now on a much smaller scale.

## Dimensions

Choose any multiple $\lambda$ of $\Delta$ in $[.5k/(UV),.6k/(UV)]$. This interval has length at least $\Delta$ since $10\Delta UV< K$. Take all $j=\lambda rs$ with $r,s$ primes in $(U,R], (V,T]$ respectively. The intervals are disjoint and the products are distinct. We have $.5k<j\le .90k<\sqrt N<p$. Write $m,n$ for the two prime counts.

By [Rosser and Schoenfeld, Theorem 4](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7), $|\vartheta(x)-x|\le x/(2\log x)$ throughout the ranges used here. Indeed $V>1080$. Thus

```math
m>.15 U/(4\ell),\qquad n>.08 V/\log T>10 .
```

Use $\log R<4\ell$, since $3\ell-3\log\ell>\log(1.2\cdot10^7)$. The error on the difference at the two ends for $s$ is at most $2.25V/(2\log V)<.17 V$. The lower bound for $n$ increases with $V$. We have $mn\le RT<2UV$.

Two useful consequences are

```math
(3m/4)\log U>\log(pR),\qquad
     (n/2)\log V>\log R .
```

For the first use $\log U>\ell$ and $\log(pR)\le L+4\ell$. For the second use $.04 V\log V/\log T>4\ell$.

## Overlap

For a nonzero frequency $h$ modulo $p$, let $b_{rs}$ be the centered integer representing $h/(\lambda rs)\pmod p$. Call a cell quiet if $2T|b_{rs}|<p$. Suppose fewer than $mn/16$ cells are outside this condition. More than $3m/4$ rows have more than $3n/4$ quiet cells.

In a single such row, $rsb_{rs}$ is the same integer on every quiet cell. It is congruent to $h/\lambda$ modulo $p$, divisible by $r$ and strictly between $-pr/2$ and $pr/2$. For two such rows their integers agree modulo $p$ and are divisible by every one of more than $n/2$ common column primes. Since the product of those primes exceeds $R$, and the integers have difference of magnitude less than $pR$, they agree. The resulting integer is nonzero modulo $p$ and divisible by a product of row primes exceeding $pR$. This is impossible.

After erasing at most $mn/32$ cells the remaining energy therefore satisfies

```math
\sum_{\rm remaining}(b_{rs}/p)^2
        \ \ge\ \frac{mn}{128T^2}
        \ >\ \frac{375000\cdot10}{128\cdot160^2} L>L .
```

Take a uniform random subset. For a real $x$, let $\|x\|$ be its distance from the nearest integer. The characteristic function at $h\ne0$ has modulus
$\prod|\cos(\pi b_{rs}/p)|\le\exp(-2\sum\|b_{rs}/p\|^2)<N^{-2}$
by $|\sin(\pi x)|\ge2\|x\|$. Fourier inversion on the cyclic group gives each residue probability at least $(1-(p-1)N^{-2})/p>0$, proving the assertion.
