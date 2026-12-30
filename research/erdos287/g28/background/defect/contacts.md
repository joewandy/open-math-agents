# Contacts with the shortest prime rows

We give explicit bounds for [the exact construction](README.md) under the same hypotheses. Both signs of a contact mean that either neighbor is counted. A pair wholly in one set is counted only once.

## Two elementary bounds

For $1\le a,b\le L^9$, count pairs of primes $p,q>N/L^9$ with $ap\le N,\ bq-ap=\pm1$, for one fixed sign. The count is at most

$$
              \frac{10N}{abL^2} R_0(a)R_0(b),\qquad
                  R_0(a)=\prod_{\lambda\mid a}(1-1/\lambda)^{-1},           \tag{3}
$$

where $\lambda$ denotes a prime. Indeed we may assume $a,b$ coprime and of opposite parity. Repeat [the two-form sieve](../alternate/pairs.md#two-linear-forms) with $w=r=1,\ T=N,\ z=N^{.47},\ |d|=1$. All primes dividing $ab$ are below $z$ and both counted primes exceed it. The proof before comparing its errors gives an upper bound

$$
       \frac{N}{ab}\frac{2\mathfrak S_z}{(.47L-2)^2}+ z^2(1+\log z)^2 .
$$

Here $\mathfrak S_z\le R_0(a)R_0(b)$ directly from the product. The first coefficient in units of $N\mathfrak S_z/(abL^2)$ is below 9.2. The error divided by $N/(abL^2)$ is at most $L^{22}\exp(-.06L)<.01$ at 4800 and decreases thereafter. This establishes (3).

For $0<U\le V$ we use

$$
        \sum_{U\le a\le V} R_0(a)/a \le 2(1+\log (V/U)).
$$

Expand $R_0(a)$ as a sum over squarefree divisors $d$ of products of $1/(\lambda-1)$. For each $d$, sum $1/j$ over $U/d\le j\le V/d$, bounding by $1+\log(V/U)$. The overall multiplier is at most

$$
         \prod_\lambda(1+1/(\lambda(\lambda-1)))
       \ \le\ \exp(1/37)\prod_{\lambda\le37}(1+1/(\lambda(\lambda-1)))<2
$$

by telescoping the tail over all integers, and $\exp(1/37)<37/36$. Restricting to $\Delta\mid a$ with $1\le a\le V$ gives the alternative bound $4(1+\log V)/\Delta$, by writing $a=\Delta j$ and using $R_0(\Delta j)\le2R_0(j)$.

## Application

In $Y$ the cofactor is at most $K$. Summing (3) over both cofactors in positive order gives $P(Y)\le40(1+\log K)^2N/L^2$. If a site in $Y$ is outside $F$, its cofactor is greater than $.13L/1.47>L/12$. Thus $P(Y)-P(F)$ is at most

$$
   80(1+\log K)(1+\log(12K/L)) N/L^2
       <80(1+\log K)(3.5+\log(K/L)) N/L^2 ,
$$

allowing the cofactor restriction on either side.

For $J_p$ with $p\le N/L^9$ the number of sites used over all such $p$ is at most $2UVN/L^9<N/L^3$, using the dimensions from [the rectangular construction](rows.md). Count both neighbors. For the rest, each cofactor $a\le L^9$ of a site in $J$ is divisible by $\Delta$, since the prime $p$ is odd. By (3), contacts with $Y$ for both signs cost at most

$$
      \frac{160(1+9\ell)(1+\log K)}{\Delta}\frac N{L^2}
          < 560N/L^2 ,
$$

since $\Delta\ge16\ell^2,\ \log K\le6\ell,\ \ell>8.4$.
