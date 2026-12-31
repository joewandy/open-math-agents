# Negative integral for the weighted test

For the fixed [w1900.json coefficients](../weighted/w1900.json), the
[integer verifier](verify.py) proves

```math
0.04239734322212397543 \le \nu(1) \le 0.04239734322503792721 ,
  \qquad
  \nu(t)\le 0.04239734748303318765 \quad (|t-1|\le10^{-10}).
```

In particular $\nu(t)<0.042397348$ throughout that interval.
Every negative profile there has at least three occurrences in the
marked bins, and the smallest coordinate lies in $[4/68,16/68)$.
The absolute correction is at most $3336.664604$, including the profile
with 17 occurrences in bin 4 that enters just above total one.

This check adapts the [polynomial slice method](../packingnu/README.md)
to the new coefficients. It is independent of the optimizer and uses
only integer arithmetic. The bounds concern a continuous integral and
finite bin profiles. They establish no statement about actual primes,
the analytic transfer or the choice of coefficients.

## Definition

Set $n=68,\ q=4$. For an ordered tuple $x_i\ge q/n$ with total
$t$, put $b_i=\lfloor n x_i\rfloor$. Thus each bin is closed on
the left and open on the right. The JSON header is `[68,4,20,3610]`.
The last two parameters do not enter this integral. Write $c$ for
the stored integer coefficients with missing keys set to zero, and
add $c(\varnothing)=10^6$. Define

```math
F(b)=\sum_{J\subseteq\{1,\ldots,r\}}c(\operatorname{sort}(b_i:i\in J)),
 \qquad A(b)=F(b)/10^6,\qquad E(b)=\max(-A(b),0).
```

Subsets select occurrences separately, even when several bins coincide.
With $x_r=t-\sum_{i<r}x_i$ the integral is

```math
\nu(t)=\sum_{r\ge2}\frac1{r!}
 \int_{\min_i x_i\ge q/n} E(b)
       \frac{dx_1\cdots dx_{r-1}}{x_1\cdots x_r}.
```

## Support and extrema

The 497 nonempty keys use only bins $4,\ldots,17$. Each of these
14 bins occurs as a singleton. Terms containing any higher bin vanish.
For zero, one and two occurrences in the marked bins, the verifier
checks the constant, the applicable singleton terms and the pair term
directly. The respective minima of $F$ for the 1, 14 and 105 sorted
profiles are $10^6,0,0$. The 105 pairs include all 14 repeated-bin
cases. Consequently $E>0$ requires at least three marked occurrences
regardless of the total. Each is in $[4/68,18/68)$. Their sum for any
three is strictly below $54/68$, so $r\ge4$ for $t\ge54/68$.

For $|t-1|<1/68$, write $k=68-\sum_i b_i$. Since
$\sum_i(68x_i-b_i)=k+68(t-1)$ lies in $[0,r)$, the only possible
integer values of $k$ are $0,\ldots,r$, and $r\le17$.
The following exhaustive counts separate the two boundaries.
Each profile is a nondecreasing bin list. The ordered column counts
distinct orderings of the negative lists.

| Range | Profiles | Negative | Ordered negative | Maximum $E$ |
| --- | ---: | ---: | ---: | ---: |
| $k=0$ | 31,498 | 9,403 | 145,624,690 | 3336.664604 |
| $0<k<r$ | 120,290 | 37,446 | 353,718,757 | 2283.698144 |
| $k=r$ | 12,456 | 3,422 | 5,739,806 | 579.758121 |

* At $t=1$ the middle row has positive slice volume. The first
  row is possible at a single lower corner per ordering, hence has
  zero slice volume. The last row is excluded by the open upper faces.
* For $1<t<1+1/68$ there are **46,849** negative profiles, combining
  the first and middle rows. For $1-1/68<t<1$ there are **40,868**,
  combining the middle and last rows. The union has **50,271**.
* Each row has minimum marked count three and minimum length four
  among negative profiles. Each row has maximum upper endpoint
  $(\min_i b_i+1)/68=16/68$ among negative profiles. A witness is
  $(15,15,15,j)$ with $j=23,20,19$ in the respective rows,
  all giving $A=-0.125$. The upper endpoint is a strict bound on
  the smallest coordinate. At total one in the $j=20$ example, the
  four within-bin offsets can be $1-\epsilon,1-\epsilon,1-\epsilon,   3\epsilon$ for arbitrarily small positive $\epsilon$.
* In each row the maximum of $|A|$ equals the listed maximum of
  $E=|E|$. These are attained by 17 fours, by 14 fours and two
  fives, and by 10 fours and three fives, respectively. In particular
  using the interior maximum alone would miss the largest correction.

## Slice calculation

For $|t-1|<1/n$ there are at most 17 coordinates. Sort the bin list
$b$ and put $M(b)=\prod_j m_j!$, where $m_j$ is the multiplicity
of bin $j$. All $r!/M(b)$ orderings give equal integrals, since
permuting coordinates on the sum slice preserves the eliminated-coordinate
measure. Put $k=n-\sum_i b_i,\ y_i=n x_i-b_i$, and

```math
g_j(y)=\mathbf1_{[0,1)}(y)/(j+y),\qquad
 H_b=g_{b_1}*\cdots*g_{b_r}.
```

Here each factor is defined to be zero off the indicated interval.
The contribution of the sorted list is

```math
\frac{n E(b)}{M(b)} H_b(k+n(t-1)).
```

The $r$ reciprocals contribute $n^r$ and the independent differentials
contribute $n^{1-r}$. At $t=1$, only $1\le k\le r-1$ have positive
slice volume. The endpoints have zero volume since $r\ge2$. The
verifier partitions $n-k$ into exactly $r$ nondecreasing integers
at least $q$ by choosing each next bin up to the remaining average.

To enclose $H_b(k)$, take $p=10,\ D_j=2j+1$ and

```math
P_j(y)=2\sum_{a=0}^{p-1}D_j^{p-1-a}(1-2y)^a.
```

The identity $(j+y)P_j(y)=D_j^p-(1-2y)^p$ gives the pointwise
bounds on $0\le y\le1$

```math
0<\frac{P_j(y)}{D_j^p}\le\frac{1}{j+y}
      \le\frac{P_j(y)}{D_j^p-1}.
```

Consequently a **single polynomial slice integral** suffices for
both endpoints. To compute it, form

```math
B(z,u)=\prod_{i=1}^r\sum_{\ell=0}^{p-1}
  \big(P_{b_i}^{(\ell)}(0)-zP_{b_i}^{(\ell)}(1)\big)u^\ell .
```

Write $B_{a,\ell}=[z^a u^\ell]B$. The integral of the polynomial
product over the unit cube at sum $k$ is exactly

```math
I_b(k)=\sum_{a=0}^{k-1}\sum_{\ell=0}^{r(p-1)}
 B_{a,\ell}\frac{(k-a)^{r-1+\ell}}{(r-1+\ell)!}.
```

Indeed, inclusion-exclusion shifts $a$ coordinates above their upper
faces by one unit, leaving a nonnegative simplex at sum $k-a$.
Expand each polynomial about the corresponding endpoint. The integral
of $\prod_i(y_i^{e_i}/e_i!)$ on a nonnegative sum-$s$ simplex is
$s^{r-1+\sum_i e_i}/(r-1+\sum_i e_i)!$ by repeated beta integration.
This explains the derivatives in $B$ without individual factorial
denominators. Terms at or past $a=k$ have zero volume.

`prefix_coefficients` multiplies all but the last factor of $B$.
`last_factor` applies the last factor directly to the integration
weights. `integral` returns $(pr-1)!I_b(k)$, an integer. Divide by
this factorial and by $\prod_i D_{b_i}^p$ or
$\prod_i(D_{b_i}^p-1)$ for the lower or upper bound. Include the
profile weight $n E/M$ before rounding each bound outwards to a
multiple of $10^{-20}$. All arithmetic through the final comparison
uses integers.

## Varying the total

Each factor $g_j$ has total variation $2/j$ and both its integral
and supremum are at most $1/j$. Translating the first factor by $h$
changes it in $L^1$ by at most $2|h|/b_1$, by integrating its
variation over intervals of length $|h|$. Use the supremum for the
second factor and the integral for each remaining factor to get

```math
|H_b(s+h)-H_b(s)|\le 2 |h| /\prod_i b_i .
```

For $|t-1|<1/n$, the only extra integer values of $k$ needed are
$0,r$. Both are included, even in dimension 17. Summing over this
expanded range gives

```math
|\nu(t)-\nu(1)|\le L|t-1|,\qquad
 L=\sum_{b}\frac{2n^2 E(b)}{M(b)\prod_i b_i}
 \le 42.57995260436302249842<43.
```

This proves the stated bound for $|t-1|\le10^{-10}$.
