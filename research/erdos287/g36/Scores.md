# A second hit with the remaining length chosen at each term

Use the [arithmetic sample](Sample.md). Each site $n$ has a single set of prime hits in eight groups with $K=2^{36}$ labels each. The [transfer proof](Estimates.md) justifies the reference calculation below for those actual hits. All logs are natural.

## The common and marked sums

Take

```math
\delta=.088,\quad c=.0029,\quad Y=.00045,\quad
 L=.107,\quad b=2L,\quad a_*=.24998-Y=.24953.
```

Put $R=wV,\ h=cV/k$ and

```math
y(m)=\frac{{\bf1}_{m\le X^Y}}{1+\log(m)/h},\qquad
 I=\sum_m y(m)^2/m,\quad J=\sum_m y(m)/m,\quad
 \kappa=J/R,\quad p_0=J^2/(RI),\quad t=Kp_0 .
```

Only these two normalizing sums $I,J$ use all positive integers coprime to $W'$. A star means **squarefree** integers coprime to $W'$, including 1. Use this support for each polynomial variable, allowing shared primes between variables. At label $i$ let

```math
Z_i(m)=\prod_{p\mid m}\left(1/p-{\bf1}_{p\mid T_i(n)}\right).
```

On a specified set of labels choose a subset of long ones. For each of these use $m>X^Y$ with weight $\kappa$, and record its group and $x=\log(m)/V-Y$. Collect these in $A$ and write $s=\sum_{u\in A}x_u$. Entries have distinct labels, even if all their recorded data agree. At all other labels use $m\le X^Y$ with weight $y(m)$. Require the sum of $\log(m)/V$ over just the short arguments to be at most $\delta$. Multiply all weights, the factors $Z_i(m)$ at their own labels and the specified coefficient for $A$. Sum over all assignments once.

Set $f_g(\varnothing)=1$. On a single entry with $0<x\le L$ set $f_g=u(x)=-1$ in group $g$, and $f_g=v(x)=3/2-x/L$ in any other group. The value is zero in all other cases. For label $i$, use $J$ times the sum just defined on labels other than $i$, with coefficient $f_{g_i}$. Call this $F_i$. The prefactor $J$ spends no length. On all labels use the sum with coefficient

```math
B(A)=t\sum_{g=0}^7 f_g(A)+\sum_{u\in A} f_{g_u}(A\setminus u)
               \quad (|A|\le2,\ s\le b)
```

and zero outside that domain. Here $g_u$ is the group of entry $u$. Call this sum $H$.

Write $P_i={\bf1}_{T_i(n)\ {\rm prime}}$ and

```math
S_1=\sum_i P_iF_i,\qquad D_1=\sum_iP_iF_i^2,\qquad
  U_1=\sum_{i\ne j,\ g_i=g_j}P_iP_jF_i^2.
```

These are ordered pairs with the score of the first label squared.

## An auxiliary square at the partner

For each ordered pair in $U_1$, evaluate $Z_j(m)$ in $F_i$ as $1/m$. Keep the short cap, including the argument at $j$ if short, and all long coefficients and restrictions, including a possible long argument at $j$. Now form two numbers per term, **both excluding $j$**. Let $r$ be the sum of the short logarithms divided by $V$ and $s$ the sum of the remaining long $x$'s. Multiply the term by

```math
\frac{1}{G(\alpha)}\sum_{d\le X^\alpha}^{*} Z_j(d),\qquad
 G(\alpha)=\sum_{d\le X^\alpha}^{*}1/d,\qquad
                  \alpha=a_*-r-s\ge .05453 .
```

Call the sum of these modified terms $R_{ij}$. At a prime $T_j(n)>X$ each such factor equals one and every evaluation is exact. Thus

```math
P_iP_j F_i^2\le P_i R_{ij}^2 .                           \tag{1}
```

There is just **one square of the entire sum**. Two terms with different $r,s$ may cross. Each term before squaring spends at most $r+s+Y+\alpha=.24998$ in moving congruences. In particular every cross product fits below .499985. Neither the length of an average term nor the cost of a diagonal product is used to prove this.

## Moment calculation

Write $[T]=\sum_n T(n)/(8t N_0 I^k)$. The actual bounds we need are

```math
[2S_1H-H^2]\ge 2.62,\qquad [D_1]\le1.214,\qquad [U_1]\le1.392. \tag{2}
```

If all hits at each point were in at most one group then Cauchy's inequality on those hits would give
$2S_1H-H^2\le S_1^2\le D_1+U_1$, also for signed scores. But $2.62-1.214-1.392=.014>0$.

Here is the reference calculation with losses justified in [Estimates](Estimates.md). At a marked prime count density $1/R$ and replace any variable on the mark by its value $1/m$. Other variables must match their partner at the same label, contributing $1/m$. Each ordinary short match gives $I$, with its length distributed by $y(m)^2/(mI)$. Each long match instead gives $\kappa^2 R\,dx$, a ratio $p_0\,dx$. At an evaluated label the short or long sum gives $J$ or $J\,dx$. Use exact $I,J$ throughout, and replace the number of ordered choices of a few distinct labels of specified groups by $K$ per label.

For $H^2$, after the factor $1/(8t)$, integrate $B^2$ over the configurations with $l=0,1,2$ long labels, measure $t^l/l!$ times the sum over all group assignments and ordinary length in the $x$'s. The support is $s\le b$. For $S_1H$ the marked label $i$ of group $g$ may be short in $H$, giving a coefficient $p_0 f_g(A)$ against $B(A)$ per available label. Summing these choices gives $t\sum_g f_g(A)$ after the distinct-label replacement. If $i$ is long in $H$, use $J\kappa R/(RI)=p_0$ for this distinguished entry, the same factor as in the measure. Its coefficient is $f_{g_i}(A\setminus i)$. Together the two possibilities give $B(A)$ itself against $B(A)$. Both brackets thus give the same rate $\mathcal P$. For $D_1$, the mark alone gives $p_0$, cancelling the normalization after summing it. The rest gives the integral of $f_g^2$, denoted $\mathcal N$.

Put $H_2(x)=u(x)^2+7v(x)^2$. All unmarked single integrals below are over $[0,L]$. Then

```math
\begin{split}
 \mathcal P&=8t+b+12tL+8tL^2+t^2\int (u+7v)^2
                                  +t\int (b-x)H_2(x)\,dx,\\
 \mathcal N&=1+t\int H_2(x)\,dx,\\
 \mathcal U(a)&=t(1-L)^2/a+t^2\int H_2(x)/(a-x)\,dx \quad (a>L).
\end{split}                                                        \tag{3}
```

Indeed the empty configuration gives $8t$ in the first line. One entry gives the integral over $[0,b]$ of $(1+t(u+7v))^2$ with the lines extended by zero beyond $L$. In the two-entry term, the squares of the summands contribute $t\int(b-x)H_2$. Their cross term gives $t((\int u)^2+7(\int v)^2)=8tL^2$, since $2L=b$ and the functions are symmetric in the two groups.

For the right side of (1), the remaining ordinary matches force **identical $r,s$** in both terms. The matched fresh divisor at $j$ costs exactly $1/G(a_*-s-r)$. When no long label remains, the two alternatives at the evaluated $j$ give $J(1+\int u)=J(1-L)$ on each side after removing evaluated caps. Both alternatives have the same $k-2$ ordinary short variables. When a long label remains, $j$ must have been short and its evaluated factor is $J$. There are then $k-3$ ordinary short variables. Thus the two nonnegative contributions are precisely those in $\mathcal U$ with each $1/(a-s)$ replaced by

```math
\mathbb E\frac{{\bf1}_{r\le\delta}}{a_*-s-r},           \tag{4}
```

taken on the indicated short variables, with the integrand set to zero outside the cap. This follows also by counting the partners $j$ in group $g_i$, giving $Kp_0=t$ once the ratio $R/G$ is separated. The indicator in (4) must remain.

The [variance calculation](Estimates.md) bounds each (4) by $1.00034/(.179438-s)$. The exact arithmetic gives

```math
2.630<\mathcal P<2.631,\qquad \mathcal N<1.211,\qquad
               1.00034\,\mathcal U(.179438)<1.384 .
```

With error less than .0005 in each of the four brackets, these imply (2). In comparison, replacing $r$ by the fixed budget $\delta$ in the auxiliary length gives $\mathcal P-\mathcal N-\mathcal U(.16153)<-.10$ with the same coefficients. The fixed test does not certify the conclusion. This comparison concerns just these parameters.

The numerical log records outward enclosures. For logarithms, reduce to $[1,2]$ by powers of two and sum the odd series in $z=(x-1)/(x+1)$ through degree 53, bounding the remainder by $2z^{55}/(55(1-z^2))$. For the reciprocal integral use the first 100 terms of the geometric expansion of $1/(a-x)$. The lost integral is at most $(L/a)^{101}\int_0^1 H_2(Lz)\,dz/(1-L/a)$. All rates are increasing in $t$, so evaluating the two endpoints suffices.
