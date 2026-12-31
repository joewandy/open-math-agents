# Counting the rotations in the second trace

The estimate in [Reduced](../assign/Reduced.md#column-at-the-second-cusp) relies on a finite count with **two actual factors of the level**. The count still has to work if the two products agree with their target exactly. [G41Modular](G41Modular.lean) proves the count with all four cases and the average over the first auxiliary modulus. This checks part of the new arithmetic argument. It gives no estimate for prime pairs on its own.

## Which data are counted

Hold the two rotation moduli, signed numerators and the trace factor $b$ fixed. They may change from one block to the next. The definitions **Box**, **Entry**, **Side** and **Fits** have the following meaning in Reduced.

| Code | Mathematical value |
|---|---|
| $x,y$ | $a,a'$, both in $[1,A_0]$, with the code field A denoted here by $A_0$ |
| $m,n$ | $q_*D_0,\widetilde q_*\widetilde D_0$, where $q_*=\Delta q$ |
| $r,s$ in Box | the nonzero signed integers $q_*\alpha t,\widetilde q_*\alpha\widetilde t$, with signs absorbed into the frequencies |
| $z,w$ | a unit and its inverse, each in $[0,c_*)$, with $c_*=\operatorname{lcm}(xb,yb)=xyb/(x,y)$ |
| $i,j$ | rotations in $[0,m),[0,n)$ |
| $r_1,r_2,s_1,s_2$ in Entry | signed representatives with absolute values at most $H$ and within-column differences at most $K$ |

The residues for the first column are $rz+i xyb$, reduced modulo $mxb$ and $myb$. The second column uses $sw+j xyb$, modulo $nxb$ and $nyb$. The rotation still multiplies **$xyb$** after the level changes. The code assumes $(m,x)=(m,y)=(n,y)=1$ and $\max(|r|,|s|)<\min(xb,yb)$. The stronger coprimality in [Moving](../assign/Moving.md) suffices. In the application the size guard follows from $d-K_0>.05017,\ \sigma\le .025$ after the small length losses. The proof counts any finite set of these distinct entries. Splittings of $x,y$, extra labels, and terms with the same entry from different blocks still need the payments in the paper.

## Exact estimate

Take $\tau$ bounding the number of positive divisors of every nonzero integer of absolute value at most $H^2+|rs|$. Put

```math
W=1+\lfloor 2H^2/b\rfloor,\qquad
 O=(1+\lfloor2K/(bm)\rfloor)(1+\lfloor2K/(bn)\rfloor).
```

Write $g=f\gcd(b,q_*)$ with $q_*\mid m,\ |r|=q_* f$.
The formal conclusions **reducedCount** and **collect** give

```math
\#\text{entries}\ \le\
 g\left(4\tau^2 A_0^2+4\tau^2 A_0 O+2\tau^3 W O\right).
```

The proof only needs the actual inverse relation, the congruences and size bounds above.

* The differences between representatives are multiples of $bm,bn$. The products $r_1s_1,r_2s_2$ are nonzero and agree with $rs$ modulo $xb,yb$ respectively. A fixed nonzero product gives at most $2\tau$ ordered signed factorizations.
* If both products equal $rs$, choose both factorizations and allow all $A_0^2$ pairs of factors. If just one equals $rs$, factor that one first. There are two orientations, at most $O$ choices of the other pair of representatives, one free factor and at most $\tau$ choices for the other factor since it divides a nonzero difference. If neither equals $rs$, there are at most $W$ first products and at most $O$ offsets after factoring. Both factors divide nonzero differences.
* After fixing both factors and all four representatives, two possible units agree modulo $c_*/\gcd(c_*,|r|)$. The quotient upon division by that modulus distinguishes them. **uniqueEntry** also recovers the inverse and both rotations. **smallLift** gives $\gcd(c_*,|r|)\le g$. There is no factor $(x,y)$ left in this step.

For the average, fix $b=\Delta b_0$. On any subset of $1\le q\le Q_0$, if the bracket above is bounded by $U$, **averageCount** gives an upper bound $U\Delta f\,\tau(b_0) Q_0$ on the total count. Here $\tau(b_0)$ is the actual divisor count. The proof sums over multiples of each divisor. It permits different boxes and different sets of representatives at different $q$.

## Comparison with the paper

**uniformScale** implies that for positive integer bounds $X\ge\max(K/(bm),K/(bn))$, $Y\ge H^2/b$, the bracket is at most

```math
4\tau^2 A_0^2+36\tau^2 A_0 X^2+54\tau^3 Y X^2 .
```

In paper notation $A_0\ll A$, $X\ll D_j(A/J)$ and $Y\ll D_j^2 B_1 Q^2 D^4(A/J)^2 R_1^2$, allowing the intersection and length factors in [Review, item 3](../Review.md#corrections-and-conventions). Use integer upper bounds at least one. Thus the three terms have the claimed orders $A^2,\ A(A/J)^2,\ B_1Q^2D^4(A/J)^4R_1^2$ apart from the stated guards and divisor powers. The last term retains $D^4$. This comparison of lengths, the Fourier truncation, weights, the additive denominators, and both spectral trace formulas are outside the formal proof. The [earlier count](../spectral/Count.md) had a different unit modulus $xyb$. The result here concerns the reduced modulus only.

See the [combined Lean replay](../LEAN.md).
