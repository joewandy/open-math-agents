# An explicit upper bound for pairs averaged over their distance

Use natural logarithms and $L=\log B\ge4800$. We work in intervals of length $T=B/4$. The proof below is a two-dimensional Selberg sieve with a direct comparison for the denominator and a triangular average over differences. We will apply it to [the order of forced omissions](README.md). It needs no estimate on the distribution of primes in progressions.

## Two linear forms

Let $a,b$ be coprime positive integers, $r,w$ positive integers, $w\le512$, and $w r a b\le L^2/1024$. Take a nonzero integer $d$ with $|d|\le 200 L$. Count positive primes $p,q>B/L$ satisfying

$$
                   bq-ap=d,\qquad w r a p\in I
$$

in any half-open interval of length $T$. The count vanishes if $d$ shares a prime factor with $ab$ or if $abd$ is odd. In the other cases our upper bound is

$$
       \frac{8.2 T}{w r a b L^2}\,\mathfrak S(a,b,d),\qquad
 \mathfrak S(a,b,d)=\prod_\lambda
    \frac{1-\nu(\lambda)/\lambda}{(1-1/\lambda)^2},
 \quad
 \nu(\lambda)=
 \begin{cases}1 &\lambda\mid abd,\\2&\lambda\nmid abd.\end{cases}             \tag{1}
$$

Here and below $\lambda$ ranges over the primes. Set $\mathfrak S=0$ in the vanishing cases. These claims follow for the exceptional cases because neither prime can be as small as $200L$. In the other cases $2\mid abd$ and $\mathfrak S\ge1$. Indeed the factor at two is 2 and
$\prod_{j=2}^{\infty}(1-1/j^2)=1/2$.

Write $p=p_0+b t,\ q=q_0+a t$ over the integers. The variable $t$ lies in an interval of length $Y=T/(wrab)$. There are exactly $\nu(\lambda)$ roots of $pq=0\pmod\lambda$, because the determinant is $d$. Take $z=B^{.495}$. On squarefree numbers write

$$
 f(s)=\prod_{\lambda\mid s}\nu(\lambda)/\lambda,\quad
 g(s)=\prod_{\lambda\mid s}\nu(\lambda)/(\lambda-\nu(\lambda)),\quad
 G=\sum_{s\le z}^{\rm sf}g(s).
$$

Choose real weights $c_s$ on this finite set by

$$
    \sum_{s:\,k\mid s} f(s)c_s=\mu(k)g(k)/G .
$$

By inversion $c_1=1$ and

$$
 |c_s|=\frac{g(s)}{f(s)G}
              \sum_{j\le z/s,\ (j,s)=1}^{\rm sf}g(j)\le1.
$$

Indeed $g(s)/f(s)=\sum_{h\mid s}g(h)$ and all the $hj$ in this bound are distinct. Squaring $\sum_{s\mid pq}c_s$ costs one on the prime pairs since $p,q>z$. The main term in its total is $Y/G$, by the identity

$$
 f([s,t])=f(s)f(t)\sum_{k\mid(s,t)}1/g(k).
$$

By the Chinese remainder theorem each term has absolute remainder at most $2^{\omega([s,t])}$, where $\omega$ counts distinct prime divisors. The total absolute remainder is at most $z^2(1+\log z)^2$ by summing the ordinary divisor function.

### Lower bound for the denominator

For each $\lambda\le z$, choose two independent geometric exponents with probability $(1-1/\lambda)\lambda^{-k}$ at $k\ge0$. These choices are independent over the primes. Form the two random integers $M_1,M_2$ with those exponents. A prime divides their product with probability $2/\lambda-1/\lambda^2$. We construct a squarefree number $J$ with independent prime inclusion probabilities $\nu(\lambda)/\lambda$.

* At a one-root prime put the prime into $J$ exactly when it divides $M_1$.
* At a two-root prime retain any occurrence in $M_1 M_2$. Independently add it even when absent with probability $1/(\lambda-1)^2$. This gives the required probability by multiplication of the two miss probabilities.

Let $E$ be the product of all two-root primes selected by these extra independent tosses, including any already present. Then $J\mid M_1 M_2 E$ and $E$ is independent of the two integers. Also

$$
 \mathbb E\log E\le\sum_{n\ge3}\frac{\log n}{(n-1)^2}<2.
$$

For example use $\log(j+1)\le\log j+1/j$ and bound the decreasing function $(\log j)/j^2+1/j^3$ from $j=2$ by its first term plus the integral. For real $R\ge1$, $\sum_{uv\le R}1/(uv)\ge(\log R)^2/2$, by integrating $dx\,dy/(xy)$ and rounding both coordinates down. Conditioning on $E$ and using the probability of each $J$ therefore gives, with $\mathfrak S_z$ the truncated product in (1),

$$
 G=\frac{\Pr(J\le z)}{\prod_{\lambda\le z}(1-\nu(\lambda)/\lambda)}
 \ge \frac{\mathbb E(\log z-\log E)_+^2}{2\mathfrak S_z}
 \ge \frac{(\log z-2)^2}{2\mathfrak S_z}.
$$

All pairs $uv\le z/E$ have their prime factors at most $z$, as required for the probability calculation. The last inequality follows from convexity. All primes of $abd$ are below $z$. Telescoping over the integers above $z-1$ gives $\mathfrak S_z\le1.00001\mathfrak S$.

The main coefficient $2.00002/(.495-2/L)^2$ is less than $8.18$. The remainder divided by $Y/L^2$ is at most $L^6 e^{-.01L}/1024<.019$, decreasing from $4800$, since $1+\log z<L/2$. This proves (1).

## Averaging the upper bound

Write $R(t)=\prod_{\lambda\mid t}\lambda/(\lambda-1)$. For any $D>0$ we have

$$
 \sum_{d\ge1}(1-d/D)_+\mathfrak S(a,b,d)
                        \le \frac D2 R(ab).                              \tag{2}
$$

To see this, remove the restriction $(d,ab)=1$ while keeping the one-root factors at primes dividing $ab$. Put $s=2$ if $ab$ is odd and $s=1$ otherwise. The factor at 2 together with the primes in $ab$ is $s R(ab)$, and we require $s\mid d$. At each odd prime outside $ab$ the factor is

$$
 (1-1/(\lambda-1)^2)
     (1+1_{\lambda\mid d}/(\lambda-2)).
$$

Expand the second factors over squarefree products $e$ outside $2ab$. Summing the triangle over multiples of $se$ costs at most $D/(2se)$ by integration. The remaining product cancels exactly since

$$
           (1-1/(\lambda-1)^2)(1+1/(\lambda(\lambda-2)))=1 .
$$

This argument applies also to negative differences after changing sign.

Take any $K\le L/1024$, with $wK^2\le L^2/1024$. Put $\mathcal U=\{1\le u\le K:\lambda\mid u\Rightarrow\lambda>31\}$ and $S_0=\sum_{u\in\mathcal U}1/u$. We have

$$
       \sum_{u\in\mathcal U} R(u)/u
        \le S_0\prod_{\lambda>31}(1+1/(\lambda(\lambda-1)))
        \le (60/59) S_0 .
$$

Expand $R(u)$ over squarefree divisors and bound the residual harmonic sum by $S_0$. The sum of the terms added to one in the product is at most $\sum_{j\ge16}1/(4j^2)\le1/60$ by enlarging to odd integers. Use $\exp(x)\le 1/(1-x)$.

## The off-diagonal moment used in the application

Take the sites $w u p\in I$ for $u\in\mathcal U,\ p>B/L$ prime. Suppose $H$ is a positive integer at most $200L$. A pair of distinct sites at distance $h$ belongs to at most $(H-h)_+$ common windows of $H$ consecutive integers. For $u,v$ put $r=(u,v)$, $a=u/r,\ b=v/r$. Then $h=wr|bq-ap|$. By (1) and (2), summing **both** signs, the contribution for these ordered multipliers is at most

$$
    \frac{8.2 T H}{w r a b L^2}\cdot\frac{H}{w r} R(ab).
$$

Since $r^2ab=uv$ and $R(ab)\le R(u)R(v)$, the full ordered sum is at most

$$
              8.5\,T\left(\frac{H S_0}{w L}\right)^2 .                    \tag{3}
$$

We used $8.2(60/59)^2<8.5$. There is no claimed prediction for one fixed difference.
