# How far could different weights for every prime test take us?

The [weighted prime argument](../weighted/README.md) uses one
polynomial for an entire sample of affine forms. We tried allowing
an unrelated polynomial for **each** tested prime. At the level of the
usual simplex integrals this has a sharp cost. For the present rates
even an idealized version of the group argument needs more than
$2^{5555}$ labels. Keeping the numerical short-coordinate cutoff
and the diagonal parameter of that paper raises this to $2^{5805}$.
Our construction there uses $11\cdot2^{6000}$.

There is also a [simultaneous model](model.md) with **no group
assumption**. Through $2^{911}$ labels even the Gram inequalities for
all the different tests together admit a realization with no two
incompatible labels active. The stronger cutoff gives $2^{995}$.
When the pair price reaches 3.72 and the diagonal cost is small enough,
the model works for every number of labels.

A [common score with zero-one multipliers](products.md) goes further
under the short-coordinate conditions. At $R=3.425$ it works
through $2^{489}$ labels, and at $R=3.72$ for all sizes. There is
no contact even with the stated simultaneous upper factors on every
order of intersection and all the mixed first products.

These are results about specified proof methods in a continuous
comparison model. They put no lower bound on the number of forms in a
proof using other information. No prime estimate is being disproved.
There is no new interval of the denominator conjecture in this note.

## The test, including the extra freedom

Work over the reals. There are $k\ge3$ labels, $n=k-1$, and
parameters $0<\rho\le\delta=.0095$, $R=3.425$.
For each $i$, independently choose a square integrable function
$F_i(t_{-i})$ supported where

```math
0\le t_j\le\rho\quad(j\ne i),\qquad
                         \sum_{j\ne i}t_j\le\delta .
```

The notation $t_{-i}$ omits the coordinate $i$. Use Lebesgue
measure on each nonnegative orthant, extending functions by zero.
Take

```math
v_i(t)=1_{t_i\le\rho} F_i(t_{-i}),\qquad D=\sum_i\|F_i\|_2^2>0 .
```

Define $F_{ij}=\int F_i\,dt_j$ for $j\ne i$ and

```math
X=\sum_{i\ne j}\langle F_{ij},F_{ji}\rangle,\qquad
   Y=\sum_{\substack{i\ne j\\g(i)=g(j)}}\langle F_{ij},F_{ji}\rangle .
```

Both sums count **ordered** pairs. Fubini gives
$\langle F_{ij},F_{ji}\rangle=\langle v_i,v_j\rangle$. All
calculations also work for vector-valued functions of finite dimension.

Here is the precise idealization. In a square of a sum of prime tests,
charge $\|F_i\|^2$ for the diagonal at label $i$. Use a total
upper bound $RC$ for same-group off-diagonal terms, with
$C\ge0$ and $C\ge Y$. This includes charging the product of
norms, the integral of the positive part of each product, or charging
only the positive part of their **sum of integrals**. For the lower
bound allow $\lambda D+X$ with $\lambda\le.5$. Indeed lift
$F_i$ instead to $T_iF_i=1_{t_i\le\lambda}F_i$, where
$\lambda\ge\rho$. All the off-diagonal inner products stay the
same. Projection against arbitrary linear combinations of test
functions in this space can supply at most
$\|\sum_i T_iF_i\|^2=\lambda D+X$. We give the test this entire
amount without a discount for additional support restrictions.

These formulas are the simplex version of the Cauchy comparison.
A single polynomial $f(t)$ would give $F_i=\int f(t)\,dt_i$
and $F_{ij}=F_{ji}$. Taking every $F_i$ separately removes both
compatibility requirements. The motivation for the numbers is the
[weighted calculation](../weighted/README.md#sample-and-moments),
where the bound per pair is a multiple of the ideal two-label count.
The model does not assert a universal law for actual prime pairs.

Suppose that avoiding all desired pairs leaves at most $m$ occupied
groups out of $G$. Then the square of the total score is at most
$m$ times the sum of the group squares at each sample. To contradict
this by the indicated test one needs

```math
\lambda D+X>m(D+RC).                         \tag{1}
```

Assume $1\le G\le3.72m$, $m$ a positive integer. This holds for
any grouping justified solely by forbidding separations in $[1,e]$
after normalizing the shortest separation. Place an interval of length
one at random on the circle of circumference 3.72. The labels inside
are compatible, as two of them differ by less than one or by more than
2.72. With one representative per nonempty group the expected number
inside is $G/3.72$, so the maximum is at least this. The argument
also allows other placements giving the same numerical inequality.

## Two bounds on the off-diagonal terms

First,

```math
X+\rho D=\Big\|\sum_i v_i\Big\|^2
     \le G\sum_g\Big\|\sum_{g(i)=g}v_i\Big\|^2=G(Y+\rho D).
```

Thus $X\le G C+(G-1)\rho D$. This inequality survives *every*
choice of signs of the functions. It is checked in
LabelGram.

Second, put $M_n=n\log n/(n-1)$. Then

```math
X\le\sum_{i\ne j}\|F_{ij}\|^2
                    \le\delta M_n D.                              \tag{2}
```

The first step uses the squared norm of each difference
$F_{ij}-F_{ji}$. The second is
[Polymath, Corollary 6.4](https://arxiv.org/pdf/1407.4897#page=44)
applied separately in $n=k-1$ dimensions. For completeness,
hold all coordinates of $F_i$ except $t_j$ fixed. With
$r=\delta-\sum_{a\ne i,j}t_a>0$,

```math
\left\|\int_0^r F_i\,dt_j\right\|^2
   \le \frac{\log n}{n-1}\int_0^r
                  (r+(n-1)t_j)\|F_i\|^2\,dt_j .
```

The prefactor is the integral of the reciprocal weight. A section
with $r\le0$ contributes zero. Integrate over the other coordinates
and sum over $j\ne i$. At every point the weights
$\delta-\sum_{a\ne i}t_a+n t_j$ sum to $n\delta$.
This proves (2).

The finite quadrature proof verifies the
weighted Cauchy argument, ordered marginal bound and signed variants
on product grids in Lean. A cell that meets the simplex can be charged
at the larger budget $\delta+nh$ for maximum width $h$.

## The resulting obstruction

Let $r=mR/G$ here. The maximal excess in (1), divided by $D$,
is bounded above by

```math
\lambda-m+
 \begin{cases}
   (1-r)\delta M_n+r(G-1)\rho & r\le1,\\
   (G-1)\rho & r\ge1.
 \end{cases}
```

Indeed for $r\le1$ take the indicated convex combination of the two
bounds for $X$, and for $r\ge1$ just use the first one.
It is nonpositive in both rows of this table.

| Bounds on $\lambda,\rho$ | Sufficient $M_n$ | Includes every $k$ through |
|---|---|---|
| $.5,.0095$ | $3851$ | $2^{5555}$ |
| $.48,10^{-13}$ | $4024$ | $2^{5805}$ |

To check the middle column, $G\le3,7,11$ at $m=1,2,3$,
respectively. Increase $G$ to its allowed maximum, which can only
weaken $X\le G C+(G-1)\rho D$. At $m\ge4$ use $G\le3.72m$,
replacing $r$ in the first line by $R/3.72$ and bounding the
final term there by $mR\rho$. The upper bound then decreases
with $m$. The tight case in each row is $m=3,G=11$.
The exact Lean proof also checks the
small margins. For the last column $M_n$ increases for $n>1$
by $n-1>\log n$. At each upper endpoint one may bound
$n$ by $2^a$ with $a=5555,5805$, use $\log 2<.693148$
and $2^a/(2^a-1)<1.000001$. This proves the claimed obstructions.
The log bound follows, for example, from the first ten odd powers in
$2\operatorname{arctanh}(1/3)$ with a geometric tail bound.

The bounds refer to the specified idealized rates and test, ignoring
errors. They justify changing what prime information is available
before attempting to optimize the shapes of these weights again.
