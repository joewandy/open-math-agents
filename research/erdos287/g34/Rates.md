# Evaluation of the three constants

Use the functions, measure and normalization in [Scores](Scores.md). This calculation is independent of the distribution of primes. The inputs are the rational coefficients in the table there and

```math
.72092110\le t\le .72092111,\quad
        L=.149,\quad a=.22399,\quad b=.29898\ge2L.
```

Exact rational evaluation and output give

```math
\boxed{\quad\mathcal P>4.11718,\qquad
         \mathcal N<1.07585,\qquad \mathcal U<3.03881.\quad}
```

## Reducing the projection integral

Put $W_{ij}=G_{i,j}(A)$, the integral of inserting one more long coordinate from group $j$ into the score for group $i$. Write $v_i=f_i(A)$. For this file all indices are groups. The following formulas use only configurations with at most two entries and total $s\le L$.

```math
\begin{split}
 \mathcal N&=\tfrac15\mathcal E\sum_i v_i^2,\\
 \mathcal U&=\tfrac15\mathcal E\left[\frac{t}{a-s}\sum_i(v_i+W_{ii})^2\right],\\
 \mathcal P&=\tfrac15\mathcal E\left[
 t\left(\sum_i v_i\right)^2+2t\sum_{i,j}W_{ij} v_j
 +(b-s)\sum_i v_i^2+t\sum_{i,j}W_{ij}W_{ji}\right].
\end{split}
```

To see the last formula, expand $B(A)^2$ on the larger domain of the projection. The pure first square uses just the original domain. In the mixed term remove the distinguished entry with group $j$ from the configuration, leaving $v_j$ evaluated on that remainder. The $r$ ways to distinguish an entry change $t^r/r!$ into $t$ times the smaller weight. Integrating the inserted coordinate in the other factor gives $W_{ij}$. If the two distinguished entries coincide, the range for the deleted variable has length $b-s$. For distinct entries remove both in order, getting two factors of $t$ before normalization. The two remaining integrals factor because $s+2(L-s)\le b$. This gives $W_{ij}W_{ji}$. The diagonal case $i=j$ in this last sum means different labels in the same group. It must be included.

## Exact arithmetic

At degree zero the insertions are $L(\alpha+\beta/2)$ for a line $\alpha+\beta x/L$. At degree one fix the group of the sole entry to zero by symmetry, preserving the factor of five. Then every $W_{ij}$ is a constant times $L-x$. Integrate polynomial terms directly. For the upper test use

```math
J_0=\log\left(\frac a{a-L}\right),\qquad
  J_d=(a/L)J_{d-1}-1/d\quad(d=1,2).
```

These integrate $(x/L)^d/(a-x)$ over $[0,L]$. At degree two the first group can again be fixed to zero, but sum over all five second groups, keeping the $1/2!$ factor. The triangle has area $L^2/2$, mean $s=2L/3$, and integral of $1/(a-s)$ equal to $LJ_1$. No higher-degree integration is left.

For a positive logarithm, split off powers of two and use the odd series through degree 51 in $z=(x-1)/(x+1)$ on $[1,2]$, with error at most $2z^{53}/(53(1-z^2))$. The code evaluates both endpoints of each logarithm enclosure. Only the pole integrals depend on $J_0$, and the dependence is affine. In $t$ the two upper costs have nonnegative coefficients. For the lower rate we interpolate between the two endpoints of the $t$ interval. On $0<t<1$ its second derivative has modulus below $10^5$. Indeed at each degree the absolute coefficient sum inside the last bracket is below 200 by $|v_i|\le1,\ |W_{ij}|\le L$. Sum with total weights at most $1+5L+(5L)^2/2<3$, and differentiate powers of degree at most three twice. Thus the chord error is below $10^5(10^{-8})^2/8$. This is covered by the rounding. At the lower end of the $t$ interval the values are approximately 4.11720371, 1.07583217 and 3.03878824 respectively.

This finite calculation uses no sampled large integers. The estimates needed to use the calculation for the real sample are proved separately in [Estimates](Estimates.md).
