# Scoring a prime according to its own group

This is the written sieve argument for the [fixed-maximum theorem](Theorem.md). Use [one sample](Sample.md), including its notation and estimate (D). The error estimates appear in [Estimates](Estimates.md) and the three integrals in [Rates](Rates.md). The presentation separates the scalar calculation from the passage to actual primes.

## 1. Centered divisors and configurations

Use constants

```math
\delta=.026,\quad c=.000188,\quad Y=.000001,\quad
 a=.22399,\quad L=.149,\quad b=2a-L=.29898 .
```

In particular $2L\le b,\ a-L=.07499$. Write $R=wV,\ h=cV/k$. The short quantities are

```math
y(m)=\frac{1_{\log m\le YV}}{1+(\log m)/h},\qquad
 I=\sum y(m)^2/m,\quad J=\sum y(m)/m,\quad
 \kappa=J/R,\quad p_0=J^2/(RI),\quad t=Kp_0 .
```

In $I,J$ sum over **all** positive integers prime to $W'$. For the actual polynomial variables and the fresh test use **squarefree** integers prime to $W'$, including 1. Different coordinates may share primes. A variable at label $i$ contributes

```math
Z_i(m)=\prod_{p\mid m}(1/p-1_{p\mid T_i(n)}) .
```

Here $n$ is the common sample integer.

We use the following rule on any set of labels. Choose a subset of them for long coordinates. At these use $m>X^Y$, weight $\kappa$ each, and record $x=(\log m)/V-Y>0$. Write $A$ for the unordered list of their group and coordinate pairs, $s=s(A)=\sum_{u\in A}x_u$. These are distinct labels even when the group and coordinate values coincide. At all remaining labels use $m\le X^Y$ with weight $y(m)$, requiring the product of their **short** arguments to be at most $X^\delta$. Multiply the weights, all factors $Z_i(m)$, and the specified coefficient for $A$. Sum over every assignment once. The empty choice of long labels is allowed.

Define $f_g(A)=0$ when $|A|>2$ or $s>L$, and $f_g(\varnothing)=1$. Use the following rational coefficient for one or two long labels.

| Configuration relative to the group $g$ of the hit | Coefficient |
|---|---:|
| One, same group | $-.695+.360x/L$ |
| One, different group | $.505-.424x/L$ |
| Two, both in $g$ | $.701$ |
| Two, exactly one in $g$ | $-.186$ |
| Two, together in another group | $-.164$ |
| Two, in distinct other groups | $.098$ |

The score $F_i$ for a prime at label $i$ is **$J$ times** this polynomial on all labels except $i$, with coefficient $f_{g_i}$. This is a definition, so the $J$ factor does not use up any short budget. Write $P_i=1_{T_i(n)\ {\rm prime}}$. Let

```math
S_1=\sum_i P_i F_i,\quad D_1=\sum_i P_i F_i^2,\qquad
  U_1=\sum_{\substack{i\ne j\\g_i=g_j}} P_iP_j F_i^2 .
```

Pairs here are ordered. The same-group cost uses the square of the score at the first label.

## 2. The common polynomial and the upper test

With $g_u$ denoting the group at entry $u$ define

```math
B(A)=t\sum_{g=0}^4 f_g(A)+\sum_{u\in A} f_{g_u}(A\setminus u).
```

Use **all** the labels for the common polynomial $H$, with coefficient $B(A)$ on $|A|\le3,\ s\le b$, zero elsewhere. In particular $B(\varnothing)=5t$. The shift by $Y$ in the definition of every long coordinate avoids a lower-bound correction to the integrals.

Here is the essential test on $i\ne j$ with $g_i=g_j=g$. Work on the event that $T_i$ is prime. In $F_i$ replace every $Z_j(m)$ by $1/m$, retaining the actual short product cap and long support. For each term let $A$ now denote its long entries **other than $j$**. With

```math
G(v)=\sum_{d\le X^v}^{*}1/d,\qquad
      U_j(v)=\frac{\sum_{d\le X^v}^{*} Z_j(d)}{G(v)}
```

multiply that term by $U_j(a-s(A))$. The star specifies the actual squarefree support. Sum the resulting terms, obtaining $R_{ij}$. Whenever $T_j$ is prime, $R_{ij}=F_i$, since all tested divisors are below $T_j$. Hence

```math
P_iP_j F_i^2\le P_i R_{ij}^2.                \tag{1}
```

This uses the square of the **entire** signed sum. In particular two different terms can have different levels for the fresh divisor at $j$. A prime on the second label is only used for the pointwise identity. The sum on the right tests just one prime.

Write $[Z]=\sum_n Z(n)/(N_0 I^k\cdot 5t)$. The three bounds to prove are

```math
[2S_1H-H^2]\ge4.1170,\qquad [D_1]\le1.0760,\qquad
        [U_1]\le3.0390.                                          \tag{2}
```

If at each sample point hits are confined to at most one group then
$2S_1H-H^2\le S_1^2\le D_1+U_1$. The last inequality is Cauchy in the active group, valid for signed scores. Since $4.1170>1.0760+3.0390$, (2) proves two hits in different groups on the same sample. [G34Score](lean/G34Score.lean) takes (2) with the common square root of the normalization absorbed into $F_i,H$.

## 3. The three ideal integrals

For a function of configurations write

```math
\mathcal E_{d,l}F =
    \sum_{r=0}^d\frac{t^r}{r!}\sum_{g_1,\ldots,g_r=0}^4
            \int_{\substack{x_i>0\\\sum_i x_i\le l}} F(A)\,dx_1\cdots dx_r.
```

The $r=0$ term is $F(\varnothing)$. These are finite measures, with no exponential prefactor. Write $\mathcal E=\mathcal E_{2,L}$ and

```math
G_{g,j}(A)=\int_0^{L-s} f_g(A\cup\{(j,x)\})\,dx
```

on its domain. Addition in this expression is list insertion, including multiplicity. The function is zero at degree two. The three rates are

```math
\begin{split}
 \mathcal P&=\mathcal E_{3,b}(B^2)/(5t),\\
 \mathcal N&=\tfrac15\sum_g\mathcal E(f_g^2),\\
 \mathcal U&=\tfrac15\sum_g\mathcal E\left(
          \frac{t}{a-s}(f_g+G_{g,g})^2\right).                     \tag{3}
\end{split}
```

We explain each factor. In the reference calculation two ordinary coordinates at a label must have identical arguments, contributing $1/m$ for the match. For a prime test at $i$ there is a density $1/R$ and every variable there is evaluated as $1/m$ instead. This is the diagonal calculation justified with errors in [Estimates](Estimates.md). Drop the short caps for this calculation only. A short match gives $I$. A long match replaces an $I$ by $\kappa^2 R\,dx$, a ratio $p_0\,dx$. Conditional evaluation of a short label gives $J$ and that of a long label gives $\kappa R\,dx=J\,dx$. Each available group has $K$ labels. The replacement of falling factorials by powers is quantified there.

* The single-mark square at $i$ contributes $J^2/(RI)=p_0$ after removing $I^k$. Sum over the $K$ labels per group and divide by $5t$. Matching the other coordinates gives $\mathcal N$. With no prime test, $[H^2]$ gives $\mathcal P$.
* For $[S_1H]$, first fix the long labels of $H$. A short mark at $i$ contributes $p_0 f_{g_i}(A)$. There are exactly $K-n_g(A)$ available choices in group $g$, where $n_g$ counts the long labels already used there. A long mark at a particular $u$ instead contributes $f_{g_u}(A\setminus u)$ relative to the measure already containing the matched factor $p_0\,dx_u$. Indeed $J\kappa R/(RI)=p_0$. Thus the coefficient paired against $B$ is $B-\sum_g p_0 n_g f_g$. Dropping the small finite correction gives $\mathcal P$. This also accounts for the insertion beyond $s=L$ through $b$.
* For $[P_i R_{ij}^2]$, before the fresh divisor the evaluated coordinate $j$ gives $J(f_g+G_{g,g})$ per remaining configuration. At a matching pair of configurations the fresh polynomials have the same level $a-s$. Their reference product gives exactly $1/G(a-s)$, hence the factor $J^2/(I G(a-s))$ is approximated by $p_0/(a-s)$. There are $K-1$ possible partners, up to the further exclusion of already allocated long labels. After summing, (1) gives the upper rate $\mathcal U$.

The [error proof](Estimates.md) gives absolute error less than .00002 for each of $[S_1H]$, $[H^2]$, $[D_1]$ and the sum of the upper tests. The [exact evaluation](Rates.md) gives $\mathcal P>4.11718,\ \mathcal N<1.07585,\ \mathcal U<3.03881$, which suffice for (2).
