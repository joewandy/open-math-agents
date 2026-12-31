# Freeing short prime rows to within a constant ratio of the exclusion threshold

This is the extra argument in the second counting theorem. It uses an explicit range and keeps track of the **number of bits** needed to correct residues. The dyadic definition avoids an asymptotic evaluation of the number of distinct rational sums. The Fourier and collision arguments adapt the two sources and array. The repeated dilations let us use one support for every length up to $A$. We count every row where **all** dilations are damaged, including losses arising from the actual preparation of the smaller grid.

Let $L=\log N,\ \ell=\log L\ge300,\ A=\lfloor\log_2 N\rfloor^{19}<L^{20}$. For a set of positive integers $D_0$ let $c(D_0)$ be the natural logarithm of the number of distinct rational sums of subsets of their reciprocals, including zero. Write $c_0(t)=c([1,t]\cap\mathbb Z)$. Put

```math
B=\sum_{\substack{w=1,2,4,\ldots\\w\le\ell/8}}
                 \frac{c((w/2,w]\cap\mathbb Z)}{w},
 \quad x=\left\lceil\frac{10^8 L\ell}B\right\rceil,
 \quad y=\left\lfloor\frac{L\ell}{1000B}\right\rfloor.
```

We have $\log2\le B<1+\log\ell$ by the bit count, $100x<A$, $100x/y<2\cdot10^{13}$, $\log x<1.1\ell$ and $\log(y/\ell)>.96\ell$. All prime counts below follow from

```math
|\vartheta(z)-z|\le z/(2\log z)\quad(z\ge563)
```

by [Rosser and Schoenfeld, Theorem 4](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7), including $\pi(z)\le2z/\log z$ for $z\ge10^6$ by separating at $z^{.8}$.

## Two site bounds

Use the prepared set $U$ and multiplier $D$ of [the recovery proof](recovery.md). Short prime sites are the multiples in $I$ of primes of length $k=N/p<A$. Call a prime of length $k<y$ forbidden if **no** nonempty subset of $[1,y]\cap\mathbb Z$ has reciprocal sum zero modulo that prime. Let $F$ be all its multiples in $I$, over all such primes. Every exact sum omits $F$, as does $U$, by the prime row congruence. The claims needed in recovery are the following.

1. All short sites with $k<100x$ outside $F$ together number less than $80N/L$.
2. For $100x\le k<A$ one may fix fewer than $N/L$ more sites at their $U$ bits and make the remaining sites movable. Each movable site $pj$ satisfies $j\mid Q$ and avoids endpoints and neighbors of $C\cup V$. Each row with any movable site has a pool of movable even sites whose inverse sums cover every residue modulo $p$, with both neighbors of each pool site divisors of $D$. Together these pools have size below $.03N/L$.

## The lower threshold

We first show $c_0(y)\le 100By/\ell\le .1L$. The indices without a prime divisor above $y/\ell$ have a common multiple whose logarithm is at most

```math
\vartheta(y/\ell)+\sqrt y\log y <2y/\ell.
```

Indeed only primes through $\sqrt y$ can require extra powers. Multiplying by this common multiple and bounding the real sum by $1+\log y$ gives log count at most $3y/\ell$.

For the rest group by the unique prime $r>y/\ell$, then by dyadic $w$ with $w/2<y/r\le w$. Such $w$ are powers of two up to $2\ell$. Each $r$ contributes at most $c_0(w)$, with at most $5y/(w\ell)$ primes per group. If $d_v=c((v/2,v]\cap\mathbb Z)$ then

```math
\sum_{w\le2\ell}\frac{c_0(w)}w
            \le\sum_{w\le2\ell}\frac{\sum_{v\le w}d_v}w
            \le2\sum_{v\le2\ell}\frac{d_v}v\le2(B+4).
```

All sums here are dyadic. This proves the claimed bound using $B\ge\log2$.

For a nonempty choice multiply by the least common multiple through $y$. Its positive numerator has log at most $2y$ by the same prime estimate and can have at most $3y/L$ prime divisors above $N/y$. Hence the sites from nonforbidden primes of length below $y$ cost at most $3 e^{.1L}y^2/L<N^{.11}$. Between $y$ and $100x$ sum $N/p$ over the primes. By partial summation of $\pi(v)\le 2v/\log v$ this costs at most

```math
\frac{2N(1+\log(100x/y))}{L-\log(100x)}<70N/L,
```

including both endpoints by dropping the negative boundary term. This proves claim 1.

## The support at the upper threshold

We build a fixed set $J_0$ in $(.45x,x]$ that works simultaneously for every prime $N/A<p\le N$ except at most $N/L^{90}$. Even after any $\lfloor\ell^{18}\rfloor$ deletions the reciprocal subset sums on $J_0$ cover every residue modulo each nonexceptional prime.

For each dyadic $w\le\ell/8$ take all primes $r\in(.91x/w,x/w]$, and within such a block take the indices $rj$ for $w/2<j\le w$. The row-prime ranges are disjoint, every product lies in the window and every row prime exceeds $\sqrt x$. The prime estimate gives at least $.06x/(w\ell)$ rows, since the lower and upper logarithms lie between $.96\ell$ and $1.1\ell$.

The log counts add exactly over these blocks. For the common multiple $D_0$ through $\lfloor\ell/8\rfloor$,

```math
\log(D_0(1+\log\ell))\le(\ell/8)\log4+\log(1+\log\ell)<.3\ell.
```

We used the elementary common multiple bound. If two sums agree, clear by $D_0$ times the product of all row primes and reduce modulo each such prime. As $D_0$ times each inner sum lies between zero and $r-1$, the rational sums inside each block must already agree.

Reserve a separate array of products $rs$ of primes in

```math
20L<r\le30L,\qquad .024x/L<s\le.030x/L.
```

These products lie in $(.48x,.90x]$. Remove entire dyadic groups whose row range touches this array's row range. At most two groups are lost, each with $d_w/w\le\log 2$. For $B\le4$ none is lost, since the smallest dyadic row prime exceeds $7\cdot10^8 L/B$. Thus the remaining blocks have total log count at least $.03xB/\ell$. Split into two collections with log counts at least $2L$ each by taking whole blocks, one row prime $r$ at a time, until first crossing $2L$, at a cost of at most $\ell$ in overshoot. These two collections and the array form $J_0$.

### The array has simultaneous Fourier decay

Let $n_R,n_S$ be the array dimensions, $s_*$ the largest column prime, and $D_1$ the product of the column primes. We have

```math
8L/\ell<n_R<20L/\ell,\quad
  10^5\ell/B < \log D_1 <10^7\ell,\quad s_*<10^7\ell .
```

For the column lower bound the left endpoint exceeds $10^7$ and the difference in the Chebyshev function exceeds $.003x/L$. Put $Z=\ell^{20}$. For each tested prime and $0<h<p$ let $u_{rs}$ be the centered representative of $h/(rs)\bmod p$ and set $E=\sum_{r,s}(u_{rs}/p)^2$.

Suppose $E\le Z$. Discard rows having $|u_{rs}|>p/(4s_*)$ somewhere, costing at most $16s_*^2Z<n_R/8$. Also discard rows of energy above $8Z/n_R$, costing at most $n_R/8$. On every remaining row all the integers $s u_{rs}$ are equal, since they agree modulo $p$ and have magnitude at most $p/4$. Write this integer as $v_r$. Then

```math
D_1\mid v_r,\qquad k_r=(rv_r-h)/p\in\mathbb Z,\qquad
 |k_r|\le1+30Ls_*\sqrt{8Z/(n_R n_S)}<\sqrt L\,\ell^{17}.
```

In particular all $k_r$ have a common residue modulo $D_1$, since $p$ is prime and exceeds each column prime.

Record that residue, the first $m_0=\lceil 2L/\ell\rceil$ surviving row primes and their $k_r$'s. Two pairs $(p,h),(p',h')$ with the same record have $hp'-h'p$ divisible by all these primes.
 Their product exceeds $N^2$, so the determinant vanishes and the reduced fractions coincide.

The logarithm of the number of records is at most

```math
\log D_1+n_R\log2+
        m_0\log(1+2\sqrt L\,\ell^{17}/D_1)
       <L-100\ell.
```

Indeed $10^5\ell/(1+\log\ell)>50\log\ell+80$, so the last logarithm is below $\ell/2-60$. The first two terms together cost less than $21L/\ell$, and the ceiling costs less than $\ell$. The inequalities used here, $16(10^7\ell)^2\ell^{20}<L/\ell$ and $10^7\ell<L/\ell$ hold at 300 and improve thereafter. Thus at most $N/L^{100}$ primes have any offending frequency.

### The two other factors

In each of the two collections choose uniformly among distinct rational sums, fixing a representative subset for each sum. For a prime $p$ let $X$ be its reduction modulo $p$, and $X'$ an independent copy. The sum of the squared absolute values of the Fourier coefficients of its law is $p\Pr(X=X')$. Summed over all tested primes this is at most

```math
N^2e^{-2L}+3Nx/L .
```

Indeed equality as rationals contributes the first term. Otherwise the common multiple through $x$ clears the difference to a nonzero integer of log magnitude below $2x$. At most $3x/L$ tested primes divide it. Discard primes costing above $e^{Z/2}$ in either collection. Along with the previous exceptions this costs fewer than $N/L^{90}$ primes.

After removing at most $d=\lfloor\ell^{18}\rfloor$ arbitrary indices, condition each collection on a most likely membership pattern at the removed terms and subtract their common contribution. If $d_i$ terms were removed there, the squared Fourier sum increases by at most $2^{2d_i}$, by conditioning both copies in the collision probability. Choose independent fair bits on the remaining array. Its nonzero Fourier coefficients in magnitude are below $\exp(-2Z+d/2)$, since each deletion costs at most $1/4$ in the energy and $|\cos(\pi t)|\le e^{-2\|t\|^2}$. The notation $\|t\|$ means distance to the nearest integer. By independence and Cauchy–Schwarz the sum of absolute values at the nonzero frequencies for the three combined choices is below

```math
e^{-2Z+d/2}2^d e^{Z/2}<1.
```

Fourier inversion yields every residue. No extra primes are discarded for the different deletion sets.

## Counting losses under dilation

Work now with the sites of the actual interval. For $p$ of length $100x\le k<A$, exclude from variation every site $pj$ with $j\nmid Q$, every endpoint, every site neighboring $C\cup V$ and every site neighboring **any** nondivisor of $D$. Exclusions at two short sites concern both of them. The total excluded is at most

```math
10^5 N\ell^2/L^2 .                           \tag{1}
```

To verify this, the number with $j\nmid Q$ is at most $10^4N/L^{16}$. Indeed $j<A<\sqrt N$ and such a site carries a first missing power of $Q$, whose summed reciprocals have that bound after dividing by $N$, by [G9, equation (2)](../../notes/edge-mass.md#pruning-two-kinds-of-rows-together). The endpoints cost at most two and the reserve neighbors at most $204N/L^{11}$. Contacts with other nondivisors outside $T$ cost at most $402N/L^{14}$.

For pairs in $T$ apply [the two-form bound](../defect/contacts.md#two-elementary-bounds) up to $a,b\le L^{20}$. The only change to its proof is that the normalized error is bounded by $L^{44}\exp(-.06L)<.01$. Thus the pair count is at most $40(1+20\ell)^2 N/L^2$. Count both ends to conclude (1).

Fix all excluded sites. Freeze entire rows of the exceptional primes, costing at most $N/L^{70}$ further bits. In each other row try **all** even integers

```math
.86 k/x <\lambda\le .95 k/x .
```

There are at least $.03 k/x$ choices. The indices $\lambda j_0,\ j_0\in J_0$, lie between $.387k$ and $.95k$, so the sites are strictly interior. If any trial loses at most $d$ sites to the exclusions, take the remaining terms in that trial as the pool of this row. Multiplication by $\lambda$ just scales the inverse sums by a unit.

An index $j\le L^{20}$ occurs in at most $10^9\ell$ trials in its row. Indeed each representation $j=\lambda r s$ uses a prime $r\ge e^{.96\ell}$ from the array or a dyadic block, hence at most 21 choices for that prime. The other factor $s$ of the original index ranges through integers at most $10^7\ell$, and $\lambda$ is then determined. If all trials fail there are more than $.03(k/x)\ell^{18}$ losses with multiplicity. By (1), the weight in such entire rows is bounded by

```math
\frac{10^9\ell x}{.03\ell^{18}}\frac{10^5 N\ell^2}{L^2}
                     \le \frac{10^{24}}{\ell^{14}}\frac NL
                     <.01N/L .
```

Freeze the failing rows too. The sum of all losses in claim 2 is less than $N/L$. The pools together cost at most $x\pi(N/(100x))<.03N/L$. This proves both site bounds. A frozen bit need not be determined by its prime alone, and the method needs one compatible initial selection.
