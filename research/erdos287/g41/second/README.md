# Second arithmetic check of the signed prices

For the [signed table](../assign/signed.json) and the levels emitted by
[the assignment search](../assign/trace.cpp), the directed bounds are

```math
\mu\le3.272876170465338159,\qquad
 \nu(t)\le0.035253822404633908\quad(1\le t\le1+10^{-10}).
```

The absolute logarithmic volume is at most $3.020824650940825262$.
Even rounding the second bound to .035254 gives

```math
\mu+3.511(.035254)+.00050\le3.397152964465338159<3.398 .
```

Here 3.511 and .00050 are supplied allowances. This check concerns
continuum integrals. It assumes the emitted levels and leaves their
admissibility, the transfer to primes and the external allowances to
separate arguments.

The [driver](../verify.sh) rebuilds the trace once with undefined-behaviour checks in an offline non-root container. The [second integration](price.py) pins the table and trace digests and uses its own integration code. Compare its [output](checked.txt) with the [first integration](../assign/full.txt). Both take the same 540 rows including the empty tuple and the same 3,653,461 positive levels with nine distinct values.

## Direct integral

Use the [signed convention](../../g35/Prices.md). In bin $a$ take a
labelled variable $\alpha\in[a/68,(a+1)/68]$. A row of length $r$
has signed integer entry $c$, denominator $10^8$ and repetition
factor $d=\prod_a m_a!$ from its multiplicities. For emitted integer
$v$ put

```math
b=v/136000000,\quad s=17(b-\textstyle\sum_i\alpha_i),\qquad
 g=\begin{cases}U&c>0,\\-L&c<0.\end{cases}
```

Each cell contributes $17|c|/(10^8 d)$ times the integral of $g(s)$
against $\prod_i d\alpha_i/\alpha_i$. The empty row is a point
evaluation. The cap and penalty fields of the table do not set these
prices.

The trace traverses JSON rows in order, reverses each sorted row and
splits its first $\min(3,r)$ labelled bins into twentieths, last
index fastest. The remaining positions retain their full bins in the
assignment. Within each such cell the checker subdivides the remaining
positions into twentieths **only for integration**, keeping the one
emitted level everywhere. Tied labels never move. The extra weights are
convolved by the total displacement of the refined upper endpoints.
This preserves the original cells for the prime comparison.

For a twentieth with lower endpoint $i/1360$, the mass is
$\log(1+1/i)$, $i\ge80$. The first 15 and 16 terms of the alternating
series give upper and lower bounds, rounded outwards in $10^{-24}$
units. The absolute volume uses the upper masses throughout. The signed
cost uses upper masses for $U$ and lower masses for $-L$.
Within a piece $[a,a+w]$, couple its normalized logarithmic and
uniform variables using the same uniform $u\in[0,1]$. Weighted
arithmetic-geometric mean gives
$a(1+w/a)^u\le a+wu$. Thus replacing every coordinate by a uniform
variable decreases $s$. Both choices of $g$ are nonincreasing, so
the replacement gives an upper bound.

### Directed knots

The [curve equations and signs](../../g23/weightedmu/README.md#directed-sieve-curves)
give $U=2/s,\ L=0$ on $[1,2]$ and
$(sU)'=L(s-1),\ (sL)'=U(s-1)$ above 2. The upper curve is convex.
The lower is concave separately on either side of 2. On each smooth
piece the absolute second derivatives are at most 4. Through 2 this
follows directly, and above 2 the identities
$sU''=L'(s-1)-2U'$, $sL''=U'(s-1)-2L'$ and the first derivative
bound 2 give $6/s\le3$.

Use $H=50000$ knots per unit. Each retained cell lies in
$1\le s\le10$. Integer breakpoints, including the kink of $L$, are
knots. Write $U_i=U(i/H)$, $L_i=L(i/H)$, $j=i-H$. For $i\ge2H$
the trapezoid rule on the delayed panel gives

```math
\begin{aligned}
 (i+1)U_{i+1}&=iU_i+(L_j+L_{j+1})/2+e_U,\\
 (i+1)L_{i+1}&=iL_i+(U_j+U_{j+1})/2-e_L,\qquad
 0\le e_U,e_L\le1/(3H^2).
\end{aligned}
```

Indeed the unscaled integral error is at most $4/(12H^3)$, with
sign from curvature. Both endpoints of each recurrence are rounded
outwards in units $1/P=10^{-18}$. In the doubled integer recurrence
the error guard is $\lceil 2P/(3H^2)\rceil$.

### Chords by discrete convolution

Every $v$ is divisible by $8\,000\,000/H=160$. A refined coordinate
has width $K=H/80=625$ grid steps in $s$. With the upper endpoint of each
uniform coordinate taken as origin, $Hs$ has the law

```math
m+\sum_{i=1}^r(D_i+T_i),
```

where $m$ is the integer minimum on the piece, $D_i$ are discrete
uniforms on $0,\ldots,K-1$, and $T_i$ are continuous uniforms on
$[0,1]$, all independent. Introduce another independent uniform
$T_0$. Given $Hs=x$, the random integer $\lfloor x+T_0\rfloor$
has mean $x$ and takes only the two adjacent knot values. Its mean
signed price therefore equals the chord, an upper bound for $g(s)$
on this panel. No panel straddles 2.

The calculation is deterministic. On the upper knot arrays for
$U,-L$, apply $r$ moving averages of width $K$, rounding upwards
after each. These sum out the $D_i$. The remaining shift
$\lfloor\sum_{i=0}^rT_i\rfloor$ has probabilities
$A(r+1,k)/(r+1)!$. Inclusion-exclusion for a sum of $n$ unit uniforms
gives the counts

```math
A(n,k)=\sum_{i=0}^{k+1}(-1)^i{n+1\choose i}(k+1-i)^n.
```

These are Eulerian numbers. Substitution yields the implemented
recursion $(k+1)A(n-1,k)+(n-k)A(n-1,k-1)$ with $A(1,0)=1$ and
zero outside each row. This integrates all chords using exact weights.
The remaining signed additions and normalizations use integers and
rational numbers. All displayed endpoints round upwards.

## Reversed correction

For each nondecreasing full profile $x$ of length $r\ge2$ with
entries at least 4, put $j=68-\sum_i x_i$. For the stated totals it
suffices to enumerate $0\le j<r$. At $j=r$ only an upper corner
could occur, of zero slice measure. A single prime near total 1 has
no loss. For each $r,j$ the checker weights profiles by $r!/d_x$
and confirms the count of ordered compositions by stars and bars.
The loss $E_x$ is the negative part of the sum of all marked subset
coefficients in table units. Enumerating multiplicities $k_a$ gives
the subset weights $\prod_a {m_a\choose k_a}$. There are 8,891
negative profiles at $j=0$ and 35,034 with $j>0$. All have length
at least four and smallest bin at most 14.

Put $u_i=68\alpha_i-x_i$ and $\delta=68(t-1)$. On the cube slice
$\sum_i u_i=j+\delta$ every vertex has $j$ ones, one $\delta$
and zeros, up to permutation. Two fractional coordinates would admit
opposite perturbations. The function $\prod_i(x_i+u_i)^{-1}$ is
convex by log convexity. Its permutation average has the same integral
by symmetry, and its value is bounded by the common permutation
average at the vertices. Moving the $\delta$ entry to zero only
increases that bound. The result is

```math
B_j(x)=\frac{e_j(x_1/(x_1+1),\ldots,x_r/(x_r+1))}
                  {{r\choose j}\prod_i x_i}.
```

The checker uses Newton's identities for the elementary symmetric
polynomial $e_j$, clearing a common denominator first. The factor
$68 E_x B_j(x)/(10^8 d_x)$ is rounded up in $10^{-30}$ units.
The 68 converts the density in $\sum u_i$ to density in $t$.

The cube slice volume in the first $r-1$ coordinates is exactly

```math
\frac1{(r-1)!}\sum_{a=0}^{j}(-1)^a {r\choose a}
                 (j-a+\delta)^{r-1}.
```

Expand this polynomial in $\delta$, retain its constant coefficient
and all positive higher coefficients, and evaluate at $68/10^{10}$.
The omitted terms are nonpositive throughout the allowed interval.
The constant term is checked against the Eulerian formula. The resulting
upper bound at total 1 is .035253822270288673. The extra
.000000000134345235 is an upward allowance on this vertex envelope.
It does not estimate the absolute change of the true integral.
