# Trial of cancellation at the second hit

A signed score can use long divisors in its one-prime calculation. Could their contribution vanish when a **second** prime occurs in the same group, leaving just the short product covered by [G23](../g23/weighted/count.md)? We test this in the [continuous comparison](../g23/labels/README.md). The answer is negative at the parameters below even granting that product a price of 3.425 at this much earlier scale. A redesign allowing an arbitrary residual with the classical square price also fails. These calculations are a stopping test. They make no claim about other arithmetic data.

## Trial and upper comparison

Take $g=11,\ k=gK,\ K\ge1002$. A missing useful distance allows hits in three consecutive groups, so the test uses the factor $m=3$ in the group Cauchy inequality. A short one-coordinate product has unit $L^2$ factor $\eta$ on $[0,d]$, and $p=(\int\eta)^2,\ Kp\le .13,\ 0<d\le .25$. This includes the ideal parameters $kp\le .0095\log k,\ \log k\le150$. We use the full box with an independent marked function $F_i$ on all coordinates other than $i$, without imposing the total simplex cutoff. Both signs are permitted. Use a common projection length $d\le\lambda\le.5-d$ for all functions in the test.

Let $D_j$ integrate a single variable, $D=\sum_i\|F_i\|^2$, $v_i=1_{t_i\le d}F_i$ and $X=\sum_{i\ne j}\langle v_i,v_j\rangle$. In sums with a prime on $\sum'$, use ordered distinct labels in the same group. Set

```math
Y=\sum_{i,j}'\|D_j F_i\|^2,\qquad
 Z=\sum_{i,j}'|\langle D_j F_i,\eta^{\otimes(k-2)}\rangle|^2 .
```

As in the [earlier Gram inequality](../g23/labels/README.md#two-bounds-on-the-off-diagonal-terms), $X\le gY+(g-1)dD$. Indeed sum the squared norms of the group sums, bounding each cross term by half the sum of the two squared marginal norms, then apply Cauchy to the sum of groups.

In exact cancellation $D_j F_i$ must be proportional to the one specified short direction on the remaining labels. Then $Y=Z$ and the upper comparison charges $3.425Y$. For a residual, suppose we use only an upper quadratic estimate by four times the squared norm in every direction, with the better 3.425 bound on the indicated line. Four is optimistic for the classical fresh square, which charges $1/v\ge4$ at length $v\le.25$. Even the positive quadratic form

```math
Q(h)=4\|h\|^2-.575|\langle h,\eta^{\otimes(k-2)}\rangle|^2
```

satisfies both estimates. A deduction of an upper bound from these two norm bounds alone must allow this form. This particular test still uses the sum of first-label squares on ordered pairs and the full projection lower bound $\lambda D+X$. It does not assume an upper estimate for the projection from the price of its individual terms.

In either case one must get positive excess over the comparison using $Q$. But

```math
\lambda D+X-3(D+4Y-.575 Z)\le
              -\beta D-Y+1.725 Z,\qquad \beta=2.5-9d\ge.25 .        \tag{1}
```

In fact the right side is nonpositive.

## Checking the whole class

Fix the mark $i$ and put $n=K-1$. For other labels $j$ of its group let $\Pi_j$ be orthogonal projection on the constant direction there. Put $u_j=1_j\eta^{\otimes(k-2)}$, with the unnormalized constant in coordinate $j$, and $A=\beta\,1+d\sum_j\Pi_j$. Now $Z_i=\sum_j|\langle F_i,u_j\rangle|^2$ and $\langle F_i,A F_i\rangle=\beta\|F_i\|^2+Y_i$.

The best ratio is the largest eigenvalue of the Gram matrix $(\langle u_j,A^{-1}u_l\rangle)$. Permutations of the $n$ coordinates preserve this matrix. Its off-diagonal entries are nonnegative. Indeed in the expansion by the constant projections and their complements a contributing term at distinct $j,l$ must select both constant directions. Their paired factors give $p$, the other factors squared norms, and the positive multiplier of $A^{-1}$ depends only on how many constants were selected. Thus the eigenvalue is the common row sum. Expanding on the first constant coordinate and choosing the other constant directions with squared mass $p/d$ gives that sum as

```math
\mathbb E\,\frac{d(1+B)}{\beta+d(1+B)},\qquad
                          B\sim{\rm Binomial}(n-1,p/d).
```

For instance the diagonal terms have numerator $d$ and the extra row terms count each of the other selected constant directions once. This formula includes $p=0$.

For $d\le.245$, concavity bounds 1.725 times this expectation by $1.725(.245+.13)/(.295+.245+.13)<.97$. Otherwise $\beta\ge d$, so it suffices to bound

```math
1.725\left(1-\int_0^1 x(1-(p/d)(1-x))^{n-1}\,dx\right).
```

With $z=.13/.245$, expansion through degree three bounds this from above by

```math
1.725\left(\tfrac12+z/6-.999z^2/24+z^3/120\right)<.999 .
```

Indeed the integral is decreasing in $p/d$, which is at most $z/(n-1)$. The remainder has positive sign there, and $n-1\ge1000$. The rational checks include the full binomial expansion for a finite control. Summing the estimates proves (1) cannot win.

This calculation excludes one proposed use of the pair estimate in this ideal model. A joint arithmetic estimate for a larger subspace, prices at another scale, other geometric inequalities and other uses of the prime indicators require separate tests. In particular the abstract $Q$ is not a claim about actual joint prime values.
