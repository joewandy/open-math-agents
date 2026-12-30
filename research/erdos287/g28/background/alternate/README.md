# Many changes of parity are compulsory at every scale

**G23 paper theorem for review.** We obtain a uniform restriction on a *single* exact sum throughout the missing range of Erdős 287. It gives both limiting spans a deficit of order at least $(\log\log B)/\log B$. The new ingredient at the wider end is a lower bound for changes of parity **in the order of the forced omissions**. Knowing the two parity totals separately would allow all omissions of one parity to come first.

Suppose a finite set of distinct integers greater than one has reciprocal sum one and all successive gaps at most two. Write $A,B$ for its smallest and largest members. Use natural logarithms and

$$
 L=\log B\ge4800,\qquad \ell=\log L,\qquad h=\log(B/A).
$$

Then

$$
 \boxed{\qquad
 1+\frac{\ell-1.4}{L}<h< 2-\frac{\ell}{10^6 L}.
 \qquad}                                                               \tag{1}
$$

There are more than $.5B\ell/L$ gaps of length two and more than $10^{-6}B\ell/L$ gaps of length one. The second count is forced even if one forgets the exact sum after imposing the forbidden sites below. No distribution estimate for pairs of primes at any specified displacement is assumed.

The intervals of *ratios* ruled out in (1) are thin. This result by itself excludes no entire new interval of maxima for all starts. In particular a missing pair of consecutive integers, the desired contradiction, has not been supplied.

## Why we can use the same prime several times

Put $F=\{x\le B:\text{some prime }p>1.47B/L\text{ divides }x\}$ on the positive integers. The set in the theorem misses all of $F$. Indeed $p^2>B$ and $m=\lfloor B/p\rfloor<L/1.47$. If any multiples were selected, multiply the sum by $p$ and reduce modulo $p$. Their selected cofactors $j$ have $\sum 1/j=0\pmod p$. Clearing by the least common multiple through $m$ gives a positive integer at most $m4^m<p$. The last inequality follows from $\log 4<1.387$ and $2\ell<.01 L$.

For the bound $D_m=\operatorname{lcm}(1,\ldots,m)\le4^m$, each prime power in $(\lceil m/2\rceil,m]$ supplies a factor of its prime to $\binom m{\lfloor m/2\rfloor}$ by the factorial valuation formula. At most one such power occurs per prime. The binomial coefficient is at most $2^m$ for even $m$ and $2^{m-1}$ for odd $m$, using both central entries. This proves the bound by induction starting at 1.

We use the explicit Chebyshev function bound

$$
       |\vartheta(x)-x|\le x/(2\log x)\qquad (x\ge B/L)
$$

from [Rosser and Schoenfeld, Theorem 4, page 70](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7).

## The narrower end

Integration gives $A\le1+B/e<.368B$. Also $h<2$ by charging each site to a chosen site no larger and at distance at most one, so $1/A<8/B$. Put $a=B/e+1$. For each $1\le u\le L/4$ take the sites $up\in(a,B]$ with $p$ prime. They belong to $F$, since $4/e>1.47$. All representations are unique because the prime exceeds $\sqrt B$. The number for each $u$ is at least

$$
 \frac{B-a-(B+a)/(2(L-\ell))}{uL} > \frac{.63B}{u L}.
$$

For their mass integrate the bound for $\vartheta$ by parts with weight $1/x$, using $\log p\le L$. With $\lambda=\log(B/a)>1-3/B$ this gives

$$
 \sum_{a<up\le B}\frac1{up}
 \ \ge\ \frac{1}{uL}\left(\lambda-\frac{2+\lambda}{2(L-\ell)}\right)
 \ >\ \frac{1-2/L}{uL}.
$$

Since $\sum_{u\le L/4}1/u\ge\ell-\log 4$, these omitted sites number more than $.5B\ell/L$ and have mass greater than $(\ell-1.4)/L+8/B$. Each is the middle of a different gap of length two. The total available mass is at most $h+1/A$, which proves the left side of (1).

## Ten measurements of one interval

Put $T=B/4,\ I=(.74B,.99B]$. Define

$$
 K=L/1024,\quad \mathcal U=\{u\in\mathbb N:1\le u\le K,\quad
                 \text{all prime factors of }u\text{ exceed }31\},
 \quad S_0=\sum_{u\in\mathcal U}\frac1u,\quad
 H=\lceil100 L/S_0\rceil .
$$

In particular $1\in\mathcal U$. Removing multiples of a prime $\lambda$ from a harmonic sum already restricted at other primes loses at most a fraction $1/\lambda$. Consequently

$$
  S_0\ge\max\left(1,\prod_{\lambda\le31}(1-1/\lambda)\log K\right)
       \ge .074\ell,\qquad H\le1400 L/\ell,\qquad H\le 200L ,
$$

where the product is over primes. Indeed it exceeds .1528 and $\log 1024<6.932$.

For $0\le i\le9$ set $w=2^i$. In layer $i$ mark all sites

$$
                         x=w u p\in I,\quad u\in\mathcal U,\ p\text{ prime}.
$$

The prime satisfies $p>1.48B/L$ because $wu\le L/2$. Count sites in every integer window $[n,n+H)$ with $.74B-H<n\le.99B$, writing $Y_i(n)$ for the count. The number $R$ of starts satisfies $T\le R\le T+H+1$. Each site belongs to exactly $H$ windows. Define $\mu_i=HS_0/(wL)\ge100/2^i$.

For each $u$ subtract the two $\vartheta$ estimates and use $L-\ell\le\log p\le L$. The relative error on the weighted count compared with $T/(wu)$ is at most $1.73/(.5(L-\ell))$. The resulting first moment and the second moment are

$$
 .999\,R\mu_i\le\sum_n Y_i(n)\le1.003\,R\mu_i,\qquad
 \sum_n Y_i(n)^2\le R(1.003\mu_i+8.5\mu_i^2).
$$

For the latter use uniqueness of the representation at a site, then the [averaged pair upper bound (3)](pairs.md) for all distinct sites. Its hypothesis on $wK^2$ holds even at $w=512$.

Cauchy's inequality gives the following lower bounds on the fractions of windows meeting each layer,

$$
 \frac{\#\{n:Y_i(n)>0\}}R\ \ge\ \frac{.998}{8.5+1.003\,2^i/100}.
$$

In thousandths, rounded down, these bounds are
$117,117,116,116,115,113,109,102,90,73$. Their sum is 1068. This proves that the total number of occupied layers across all starts exceeds $1.06 R$.

## Reusing an omission at another multiple

Take any occupied layer $i$ except the largest occupied at that start. Choose $x$ in this layer and $y$ in any higher occupied layer $j$ of the same window. Write $c_0=1$ and $c_i=2^i-1$ for $i\ge1$. The integers

$$
                  x'=c_i x/2^i,\qquad y'=c_i y/2^i
$$

are odd and even respectively. Both are in $F$, since their original large primes are retained. They belong to $(.37B,.99B]$ since $1/2\le c_i/2^i\le1$. Thus they are omissions in $[A,B]$. They are less than $H$ apart. Neither their order nor the choice of the pair needs to be fixed in advance.

Between two omitted sites at odd distance a cover must select a consecutive pair. Otherwise the choices would alternate and could not end on a second omission. Call the smaller member of such a selected pair a switch. A switch $s$ can account for at most $H$ starts at fixed $i$, since

$$
                    n c_i\le 2^i s < (n+H)c_i .
$$

There are only nine choices of the lower layer. Thus more than $.06 R/(9H)>10^{-6} B\ell/L$ switches are compulsory. Each gives a gap of length one.

This works even before a cover is chosen. In the ordered set of forced holes in $(.37B,.99B]$, take a consecutive pair where parity changes between the two scaled sites, including the sites as possible ends of that pair. The same counting argument applies to its right endpoint. Hence there are more than $10^{-6} B\ell/L$ consecutive pairs of forced holes of odd distance less than $H$, **without any existence assumption**. Adding further holes cannot remove the need for a parity change in each of those intervals.

Finally with $a_i$ the indicator of the actual set and $J$ its switches,

$$
 2=\sum_{i=A}^B\frac1i +\sum_{i\in J}\frac1i+\frac1A
       -\sum_{i=A+1}^B a_i\left(\frac1{i-1}-\frac1i\right).
$$

Sum $a_i+a_{i+1}=1+1_{i\in J}$ after division by $i$ and use the two endpoints. The last two terms together are at least $1/B$. Thus the switches imply the right side of (1).

## Scope of the result

The order of magnitude of the parity count for this **fixed** forced set is optimal up to constants. There are at most $O(B\ell/L)$ sites in $F$ by summing the elementary upper bound for the prime count through $B/u$ over $u<L/1.47$. The reciprocal cost on the stated interval has order $\ell/L$. Other restrictions on a true solution may impose a larger cost. Our proof gives no reason that any of the short odd distances has to be one.
