# Independent check of the weighted main term at θ = 0.019

For [the fixed coefficients](../weighted/w1900.json) and the exact cell levels of
[levels.cpp](../weighted/levels.cpp) at `68 4 20 5 1900`, the signed continuum score satisfies

```math
3.263488723836966526 \le \mu \le 3.264671040536403091 .
```

The archived prices give the slightly looser upper bound
$3.266297859085227440$. All 498 lower prices and all 491 available upper prices on the coefficient
support pass individual directed comparisons. The seven rows with no upper price have negative
coefficients and only need the lower price. No fitted objective or archive entry enters the
independent integration.

This is a finite arithmetic check with a mathematical error argument. It does not establish the
analytic applicability of the levels, bound losses in the passage to prime sums, or prove a
statement about denominators. The checks concern this fixed input only.

## Score and volume conventions

The JSON header gives $n=68,\ q=4,\ m=20,\ h=3610$. The fourth field is a search penalty. The separate
full cost check raises it to 3620 for its correction term. Neither
penalty enters this main term. Its masses and archived-price reconstruction are rounded
upwards at a different precision, so their last displayed digits can be slightly larger. The separate command line argument 1900 sets $\theta=1900/100000$.
Write $\delta=q/n=1/17$. The empty tuple has coefficient 1. Each nonempty sorted tuple
$x=(x_1,\ldots,x_r)$ has signed coefficient $c_x$ in units of one millionth and
$d_x=\prod_j (\#\{i:x_i=j\})!$.

Use the labelled box $t_i\in[x_i/n,(x_i+1)/n]$. Subdivide each of the last $\min(r,3)$
coordinates into $m$ equal parts. The others stay unsplit. In 122 rows a tie crosses the
split boundary. The choice of which labelled coordinates to split is fixed before integrating,
even within a tied bin. There is no assumption that the realized split values will be larger.
An application to ordered variables must respect this labelling or symmetrize over the
permutations inside tied bins.

For each retained subcell $C$, let $v_C$ be its integer level divided by
$S=136000000$, and $s=(v_C-\sum_i t_i)/\delta$. With $U=F/e^\gamma$ and $L=f/e^\gamma$,
the quantity checked here is

```math
\mu=\frac1\delta\sum_x\frac{c_x}{d_x}\sum_{C\ {\rm retained}}
 \int_C
 \begin{cases}U(s)& c_x>0,\\L(s)& c_x<0\end{cases}
 \prod_i\frac{dt_i}{t_i}.
```

The empty integral is a point evaluation using the level from the same rule. A zero level
contributes zero and occurs only on negative rows. Of 3,279,081 candidate cells, 1,567
were dropped, 1,563 at degree three and four at degree five.

The absolute logarithmic volume before multiplication by $1/\delta$ is

```math
A_{\rm abs}=\sum_x\frac{|c_x|}{d_x}\prod_i\log(1+1/x_i).
```

| Convention | Lower bound | Upper bound |
|---|---:|---:|
| Full volume including the empty term | 2.99455451001453128901 | 2.99455451001453128902 |
| Full volume excluding the empty term | 1.99455451001453128901 | 1.99455451001453128902 |
| Retained cells including the empty term | 2.99454492144693333546 | 2.99454492144693333547 |
| Dropped cells | 0.00000958856759795355 | 0.00000958856759795356 |
| Full volume including the empty term without dividing by $d_x$ | 3.19391228109236622474 | 3.19391228109236622475 |

## Recomputing the exact levels

Use integer units $1/S$ throughout this section. Write $Z=\delta S=8000000$,
$\Theta=\theta S$, $A=S-4\Theta-S/2500$, $B=A+S$, and $E=B-7\Theta/16$.
All are integers on this input. The cap is
$K=\lfloor\min(A-S/3,\ 662S/1000-16\Theta/5)\rfloor=80276266$.
The floors in this expression agree with the separate rounded subtractions in C++.

Sort lower endpoints and upper endpoints separately in decreasing order. These are valid
bounds on the corresponding order statistics by monotonicity in each input coordinate.
For an ordered list of upper endpoints $b_i$, define
$D=\max_i(\sum_{j<i} b_j+2b_i)$, with zero for the empty list.
Write $D_{\rm all}$ for the whole list.

The checker scans intervals once while maintaining all feasible triples $(l,h,M)$.
Here $l,h$ are sums of endpoints assigned to the first group, $R$ is $D$ on the
complementary slots, and $M=h+R$. Start at $(0,0,0)$. If $P$ is the full upper
prefix sum before adding the next interval $[a,b]$, the branches are

```math
(l+a,h+b,M+b),\qquad (l,h,\max(M,P+2b)).
```

The second update uses the complementary upper prefix $P-h$. Both $M$ and the global
demand are nondecreasing, so states exceeding $K$ may be discarded immediately. The
implementation factors 100000 out of endpoints and partial sums as an exact optimization.

For each surviving state use

```math
\begin{aligned}
 T_0&=\min(K,(B-3h)/2,(256E-551h)/624),\\
 T_1&=(A+l)/2,\\
 T_2&=\min(A-R,(B+3(A-Z))/8,(256E+551(A-Z))/1726),\\
 V&=\lfloor\min(T_0,\max(T_1,T_2))\rfloor.
 \end{aligned}
```

The two branches in C++ have a common upper bound $T_0$ and the same lower test $V\ge M$.
Taking their maximum before that test gives exactly the displayed rule. Division arguments are
nonnegative here, so integer truncation implements floor. Take the maximum admissible $V$
and return zero if none exists or if the maximum is below $\max(D_{\rm all},45S/100)$.

The result agrees with the instrumented C++ integer on every supported cell. On retained cells
the minimum of $V-D_{\rm all}$ is 4800 units, and the minimum of
$V-\max(D_{\rm all},M)$ is 400 units when choosing least $M$ among maximizing states.
These are lower support tests only. They do not measure room in the upper analytic inequalities.
No retained cell hits the $45S/100$ cutoff. Throughout the retained boxes,
$12387/10000\le s\le76179339/8000000$.

## Directed sieve curves

For $1\le s\le2$ use $sU(s)=2,\ sL(s)=0$. Above 2 use
$(sU)'=L(s-1),\ (sL)'=U(s-1)$, which also gives $sU(s)=2$ through 3.
Set $G=s(U-L)$. Then $G=2$ through 2 and $G'(s)=-G(s-1)/(s-1)$ thereafter.
For $s\ge2$,

```math
(s-1)G(s)=\int_{s-1}^s G(t)\,dt .
```

The identity holds at 2 and the two sides have the same derivative above 2. A first zero would contradict its
positive right side, so $U>L$. The equations
$sU'=L(s-1)-U(s)$ and $sL'=U(s-1)-L(s)$ give $U'<0,\ L'>0$ just above 2.
A first failure at a later point is impossible because monotonicity up to that point gives
$L(s-1)\le L(s)<U(s)\le U(s-1)$. Below 2 the lower curve is constant.

The upper curve is convex. It equals $2/s$ through 3, has continuous derivative there,
and above 3 satisfies $sU''=L'(s-1)-2U'\ge0$. Similarly $sL''=U'(s-1)-2L'\le0$
above 2. The upward kink at 2 requires separate treatment. Both curves take values in
$[0,2]$ and are 2-Lipschitz on $[1,\infty)$ by the derivative formulas and continuity.

The checker encloses the curves at $s=i/H$ with $H=400000$ on $[1,10.625]$.
For $i\ge 2H$, write $k=i-H$. Integrating the delayed derivatives and using monotonicity
gives

```math
\begin{aligned}
 iU_i+L_k &\le (i+1)U_{i+1}\le iU_i+L_{k+1},\\
 iL_i+U_{k+1}&\le(i+1)L_{i+1}\le iL_i+U_k .
 \end{aligned}
```

Use the corresponding endpoint bounds and round outwards in units of $10^{-17}$.
Only the stored knots use signed 64-bit entries. Intermediate arithmetic uses Python integers.

For fixed retained cells and levels changed by at most $\varepsilon$ in real units,
provided $s\ge1$ throughout, the absolute score change is at most
$2A_{\rm abs}\varepsilon/\delta^2\le1730.852506788400\,\varepsilon$.
This estimate does not include changes to which cells are retained.

## Upper bound by exact integration of chords

On an interval $[a,a+w]$, $w/a\le1/4$. The alternating series for
$\log(1+w/a)$ through terms 48 and 47 gives lower and upper bounds.
These rational values are rounded outwards in units of $10^{-26}$.
Products of the resulting endpoints enclose each box mass.

Use independent uniform $u_i$ on $[0,1]$. A log-uniform coordinate
$Y_i=a_i(1+w_i/a_i)^{u_i}$ and a uniform coordinate $X_i=a_i+w_i u_i$
satisfy $Y_i\le X_i$ by weighted AM-GM. Thus $s(Y)\ge s(X)$. Bounding the
conditional expectation with uniform coordinates gives an upper estimate for $U$
and a lower estimate for $L$, retaining the true logarithmic box mass in both cases.

With $J=8000$, write $z=V-S\sum_i(a_i+w_i)$. Under uniform coordinates the
argument has the law $z/Z+\sum_i V_i/J$, where $V_i$ are independent uniforms
on $[0,d_i']$ of length $d_i'=100$ for split slots and 2000 for unsplit slots.
For $r>0$ put

```math
A_j(y)=\sum_{I\subseteq\{1,\ldots,r\}}(-1)^{|I|}
        (y-\sum_{i\in I}d_i')_+^j .
```

Inclusion-exclusion of translated simplices gives the CDF of $\sum_i V_i$ as
$A_r(y)/(r!\prod_i d_i')$. In each unit interval $[k,k+1]$, integrate the
linear basis functions $k+1-y$ and $y-k$ against this law. Integration by parts
gives the following numerators with common denominator $(r+1)!\prod_i d_i'$,
using $a_k=A_{r+1}(k+1)-A_{r+1}(k)$.

```math
w_{\rm left}=a_k-(r+1)A_r(k),\qquad
 w_{\rm right}=(r+1)A_r(k+1)-a_k .
```

The checker verifies positivity, symmetry and total weight one, then combines shared
endpoint weights. For $r=0$ the law has a single atom.

At each integration endpoint $z/Z+k/J$, use the chord through adjacent directed
curve knots. This uses integer ratios $Z/H=20$ and $H/J=50$. No fine knot interval
straddles 2. Convexity bounds $U$ above by its chord, and concavity on each side of
2 bounds $L$ below. Apply the same argument over each integration interval. If a
coarse interval straddles 2, replace its lower contribution by zero. Its left endpoint
already gives zero, so only its right weight needs subtracting. The 23,362 distinct
pairs $(r,z)$ suffice since the uniform law depends only on degree.

For each row, divide the sum of lower $L$ estimates times lower cell masses by
the upper full box mass. The resulting lower price is at least the archived lower
price. Likewise divide the upper $U$ integral by the lower full box mass and
compare with each available archived upper price. Skipped cells contribute zero to
the lower price and preclude an upper price. The smallest certified slacks exceed
$7.66\cdot10^{-7}$ and $7.86\cdot10^{-7}$, respectively. All these comparisons
use exact fractions before any decimal formatting. The independent upper score uses
the unnormalized cell integrals directly, with signs, multiplicities and $1/\delta$.

## Lower bound by logarithmic means

The exact mean of a log-uniform coordinate is $w/\log(1+w/a)$. Use an upper
logarithm bound, round this mean down in units of $1/S$, then round the resulting
upper bound on $\mathbb E s$ up to the next curve knot. For a positive coefficient,
Jensen's inequality and monotonicity give
$\mathbb E U(s)\ge U(\mathbb E s)\ge U(\text{upper knot})$.
Use the lower curve enclosure there and the lower cell mass.

For a negative coefficient, cells entirely above 2 use concavity and monotonicity,
giving $\mathbb E L(s)\le L(\mathbb E s)\le L(\text{upper knot})$. Cells entirely
below 2 give zero. On the 146,576 negative cells crossing 2 use the upper knot at
the maximum of $s$ instead. Apply upper curve enclosures and upper masses before
negating. The two directions of enclosure are checked for consistency row by row.
