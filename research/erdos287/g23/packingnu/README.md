# Exact bounds for the negative part of the signed test

For the fixed coefficients w68.json, the
integer verifier gives

```math
0.04186742633012384742 \ \le\ \nu(1)\ \le\ 0.04186742633283598338 .
```

In particular $\nu(1)<0.041867426333$. It also gives
$\nu(t)<0.0423$ whenever $|t-1|\le10^{-5}$.
Every negative tuple has at least three coordinates in
$[4/68,19/68)\subset[4/68,1/3]$. This support property holds
regardless of the total.

## Definition and scope

Set $n=68,\ q=4$. For each ordered tuple $x_1,\ldots,x_r$
with $x_i\ge q/n$ write $b_i=\lfloor n x_i\rfloor$. The JSON
header is `[68,4,20,3334]`. The other two parameters in that
header do not enter this integral. Use the stored integer coefficients
$c$ on sorted bin tuples, setting absent coefficients to zero
and $c(\varnothing)=10^6$. Write

```math
F(b)=\sum_{J\subseteq\{1,\ldots,r\}}
       c(\operatorname{sort}(b_i:i\in J)),\qquad
 f=F/10^6,\qquad f_-=\max(-f,0).
```

Subsets select occurrences, including separate positions in the same bin.
With $x_r=t-\sum_{i<r} x_i$, the quantity certified here is

```math
\nu(t)=\sum_{r\ge2}\frac1{r!}
 \int_{\min_i x_i\ge q/n}
   f_-(b)\frac{dx_1\cdots dx_{r-1}}{x_1\cdots x_r}.
```

This is a continuous integral with the last coordinate eliminated.
The calculation makes no claim about actual primes, sieve estimates,
or a transfer from the integral to an arithmetic sum. It is a
computer-assisted rational bound, with no Lean dependency.

## Support, including perturbed totals

The verifier checks that every nonempty coefficient uses only bins
$4,\ldots,18$. Call occurrences in those bins active. If there
are zero, one or two active occurrences, the value is determined
by the constant, the singleton terms and the pair term when present.
The direct check includes all 1, 15 and 120 sorted cases respectively,
including repeated bins. Their minima for $F$ are $10^6,0,0$.
Thus negativity requires at least three active occurrences. Each corresponding
$x_i$ is below $19/68<1/3$, even on the allowed lower bin endpoints.
The sum of any three such coordinates is strictly below $57/68$.
Consequently a negative tuple at $t\ge57/68$ has $r\ge4$. One can designate its smallest coordinate, breaking ties by
index. In fact $\min x_i\le t/4$ in this range. The lower cutoff
$4/68$ stays fixed as the total varies.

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
\frac{n f_-(b)}{M(b)} H_b(k+n(t-1)).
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
A(z,u)=\prod_{i=1}^r\sum_{\ell=0}^{p-1}
  \big(P_{b_i}^{(\ell)}(0)-zP_{b_i}^{(\ell)}(1)\big)u^\ell .
```

Write $A_{a,\ell}=[z^a u^\ell]A$. The integral of the polynomial
product over the unit cube at sum $k$ is exactly

```math
I_b(k)=\sum_{a=0}^{k-1}\sum_{\ell=0}^{r(p-1)}
 A_{a,\ell}\frac{(k-a)^{r-1+\ell}}{(r-1+\ell)!}.
```

Indeed, inclusion-exclusion shifts $a$ coordinates above their upper
faces by one unit, leaving a nonnegative simplex at sum $k-a$.
Expand each polynomial about the corresponding endpoint. The integral
of $\prod_i(y_i^{e_i}/e_i!)$ on a nonnegative sum-$s$ simplex is
$s^{r-1+\sum_i e_i}/(r-1+\sum_i e_i)!$ by repeated beta integration.
This explains the derivatives in $A$ without individual factorial
denominators. Terms at or past $a=k$ have zero volume.

`prefix_coefficients` multiplies all but the last factor of $A$.
`last_factor` applies the last factor directly to the integration
weights. `integral` returns $(pr-1)!I_b(k)$, an integer. Divide by
this factorial and by $\prod_i D_{b_i}^p$ or
$\prod_i(D_{b_i}^p-1)$ for the lower or upper bound. Include the
profile weight $n f_-/M$ before rounding each bound outwards to a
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
 L=\sum_{b}\frac{2n^2 f_-(b)}{M(b)\prod_i b_i}
 \le 41.89720406794436946279<42.
```

This proves the stated bound for $|t-1|\le10^{-5}$.
