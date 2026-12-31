# The norm at a reduced level

Continue from [(10)](Moving.md). All letters in the arithmetic calculation denote actual lengths up to bounded-ratio changes. In exponents use $g=\log_x G$, $G=G_1G_2$ for dyadic sizes of $g_i$, and $g_2^*=\log_x G_2$. Keep a single dyadic block of these sizes and of $t,h,h',|n|$, the last three with smooth windows. Write $J,F,T$ for the frequency, difference and signed output lengths. Use $j_0=\log_x J,\ f_0=\log_x F$. Put

```math
H_0=B+X_0-.95,\qquad K_0=B-X_0 .
```

Thus $j_0\le H_0,\ f_0\le K_0$ up to the explicit guards. Use $F\asymp |t|$, including the unit range. All $\Delta$-dependent changes in this argument fit $E_{.1}$ before the crude power allowances.

## A spacing bound for divided determinants

Unlike the first estimate, $D_0=d_1d_2$ can vary over a length of order $D^2$. It is incorrect simply to count the divisors of the **output** index to find it. The needed estimate is

```math
\|\mathcal B\|_2^2\ll F A^2J^2,            \tag{11}
```

with the explicit small factors below, for the coefficient array at $u,v,n$ after the second square.

At fixed $u,v$, each of $a_1,a'_1$ divides $u/\Delta$ and each of $a_2,a'_2$ divides $v$. Hence even the choices of $g_1,g_2$ cost divisor powers alone. Also $t\mid n$. Use Cauchy on these choices. Fix $a,a'$ and $t$, and put $a_0=a/G_0,\ a'_0=a'/G_0$. The equation left is

```math
a'_0 h-a_0 h'=\lambda D_0,\qquad \lambda=n/(\alpha t)\in\mathbb Z\setminus\{0\}.
```

Here $\lambda$ is integral because $(G_0,D_0)=1$. In fact $q\Delta\mid\lambda$, so the choice of $q$ also costs only divisor factors. For any solution,
$h/D_0=\lambda\overline{a'_0}\bmod a_0$ with the trivial interpretation for modulus one. The fractions as real numbers have magnitude at most $O(J/D^2)$ and distinct ones differ by at least a constant times $a_0/D^4$. This follows on taking their cross difference, a nonzero multiple of $a_0$. Thus at most $O(1+JD^2 G/A)$ distinct fractions occur. Each fixes $h'/D_0$ by the equation. Use Cauchy on these distinct fractions. In each such class the integer triple $(h,h',D_0)$ is a positive integer times one primitive triple. The number of triples of the prescribed size is at most a constant times $(h,h',D_0)$ for **any** one of them, by the bounded ratio of the $D_0$-window. A given $D_0$ has only divisor-cost splittings.

Sum over all $n$. For each $a,a',h,h'$ with nonzero residual we now have $D_0\mid ha'-h'a$, costing divisor powers. The total multiplicity penalty on $h,h'$ is at most $\sum_{0<|h|,|h'|\ll J}(|h|,|h'|)\ll J^2(1+\log(2J))$. There are at most $O(A^2/G)$ pairs of products in the common divisor block, by summing multiples, with only divisor-cost splittings. We obtain (11), since

```math
G^{-1}+JD^2/A\ll 1,\qquad
           d-H_0-2\epsilon>.00017 .
```

The last inequality uses $d-H_0>.05018$. This proof also bounds the sum of squared norms **before** summing the different factorizations at each level.

## Column at the second cusp

Use the proof of [Transfer](../spectral/Transfer.md) with

```math
U\asymp\Delta A_1^2/G_1,\quad V'\asymp A_2^2/G_2,\quad
 L=UV',\quad
 P_0=V'C/D'\asymp A/G_2,\quad
 T\ll|\alpha|F A J/(G D^2).
```

Here $C=NR/A_2,\ D'=NR/A_1$ as in Moving. These are comparisons up to the intersection and earlier size factors. The actual level is
$l=uv=\Delta aa'/G_0$. The cusps are infinity and $1/v$, with the normalization of [Pascadi, (3.9), (3.12) and (3.13)](https://arxiv.org/pdf/2404.04239v2#page=13). The second cusp is of this type since $(u,v)=1$. In particular the mixed sum is $S(p\bar u,n;vc)$ for $(u,c)=1$, equal to the required $S(p,n\bar u;vc)$ by substitution. The same-cusp sum is ordinary at moduli divisible by $l$. This avoids a spurious extra translation. Reflection may use a conjugated reflection fixing the second cusp and reversing its horizontal coordinate, obtained from the one at infinity by the normalizing Atkin–Lehner matrix. The positive same-cusp estimate can also be applied with both frequency signs reversed by changing the eigenbasis.

As before use smooth inversion in the two log parameters and separate factorizations in the positive second sum, with divisor multiplicity. It is essential to keep $D_0$ **inside** this sum. In its second trace the two divided determinants can have different divisors $D_0,\widetilde D_0$. Let the trace modulus be $c_*=aa'b/G_0$ with $\Delta\mid b$ and $b\asymp B_1$. Write $q_*=\Delta q$, and use a tilde for the second copy. Detect $q_*D_0\mid ha'-h'a$ by residues $i\bmod q_*D_0$. Before the additive detection and four-dimensional Poisson summation extend the window and its log weights to the **real** value $\alpha t(ha'-h' a)/(G_0D_0)$, by zero outside its signed window. The normalized transverse variable in Costs still gives this argument divided by its window length up to a bounded factor. With $z_*$ a unit at the trace modulus, the first two Poisson phases, up to their opposite signs, are

```math
a_l'\left(\frac{\alpha t z_*}{aa'bD_0}+\frac{i}{q_*D_0}\right),
 \qquad (a_l,a_l')=(a,a')\text{ or }(a',a).
```

The representatives now satisfy

```math
r_l\equiv q_*\alpha t z_*+i aa'b \pmod{q_* D_0 a_l b},
```

and similarly for $s_l$ using $z_*^{-1}$. Choose one representative of each unit once. Changing its lift by the trace modulus would relabel the rotations. Put

```math
R_1=\max(1,|\alpha|FAJ/(G D^2T)).
```

Apply [correction 3](../Review.md#corrections-and-conventions) here. Measure the actual stripped factors and $q_*=\Delta q$ before identifying a large Fourier coordinate. In both representative bounds include the variable intersection factor, with $\Delta$ included, when using nominal sizes. Keep the smoothly tapered signed real unit window through Poisson summation. The total change in scale is at most $E_{.1}$.

With Fourier guard $D_j$ as in [Costs](../spectral/Costs.md) the sizes of the representatives and of the differences are bounded respectively by

```math
D_j B_1 Q D^2 (A/J)R_1,\qquad D_j B_1 Q D^2 (A/J)
```

up to fixed constants and the listed intersection costs. This is the same transverse change of variables as in Transfer because the normalized output is a bounded nonzero multiple of $R_1(ha'-h'a)/(AJ)$ in the nonempty windows. The first two frequencies after this change depend on $r_1-r_2$ and $r_2/R_1$. The integral bound is again a constant times $J^4/R_1^2$ times the annular decay.

Here are the changes to the [finite count](../spectral/Count.md). Each product is congruent to $E=q_*\widetilde q_*\alpha^2 t\widetilde t$ modulo $a_l b$. All representatives are nonzero, since $d-K_0>.05017$ while $\sigma\le .025$. The two offsets are multiples of $q_*D_0 b$ and $\widetilde q_*\widetilde D_0 b$. **No gain from the common divisor in the offsets is necessary.** The least common multiple of $a b,a'b$ is exactly $c_*$. Thus there are at most $(q_*\alpha t,c_*)\le 2|\alpha|F(q_*,b)$ lifts up to bounded changes in the difference window, where the parentheses in this last expression denote the gcd of $q_*,b$. Each unit determines its rotations, since the other factor $a'_l$ is a unit modulo $q_*D_0$ and the corresponding second modulus.

For two nonexact products, choose the first product, factor it and take the two offsets. Each of $a,a'$ then divides a known nonzero residual. For one exact product its signed factorization and the offsets leave one free factor with $O(A)$ choices. For two exact products allow $O(A^2)$ choices. Splitting the factors again costs divisor powers. In the order of (2) the three bounds inside brackets are therefore

```math
B_1 Q^2 D^4 (A/J)^4 R_1^2,\qquad
   A(A/J)^2,\qquad A^2 .
```

The two additive denominators absorb *all* choices of $q,d_1,d_2$ and their tilded counterparts, including the gcd by the divisor sum in Count and the small intersection allowance. The $D^4$ remains in the first bracket. The larger $1/c_*$ costs $G$. With $Y_2$ the exceptional parameter and $B_*=T Y_2/L$, summing the geometric terms as in (6) costs at most

```math
G F^3\left[B_* Q^2 D^4 A^2+AJ^2+J^4\right]
```

times the earlier losses. Choose $Y_2=(L/T)\max(1,J^2/(F^2 Q^2 D^4))$, using the default estimate (20) if the maximum is one. The result is bounded by $G F A^2J^2$. Indeed $2K_0<d-.05,\ K_0+H_0<d-.05017$. All regular terms obey this same allowance by (11). The proof has **not** counted factors $D_0$ for free in a norm or treated the auxiliary correction as a fixed main root.

## Prices at the reduced level

The ordinary lengths of $U,V',T,P_0,L$ have exponents $2d_1^*-\log_xG_1,2d_2^*-g_2^*,\le K_0+d+H_0-2\epsilon-g,d-g_2^*,2d-g$ respectively. Thus $T/L$ is power small and $P_0/L$ is bounded up to small losses. For the mixed argument $Y=CV'\sqrt U/\sqrt{PT}$ the lower exponent at maximum lengths is $1/2$. All truncated nonzero windows have $Y\ge10^7$ and $Y<x^3$. For $g\le.6d$ the dual exponent is strictly within $375/512$ times the level exponent. Use [Peng, Lemma A.2 and the proof of (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26) for the first averaged column. For $g>.6d$ it suffices to use the fixed option of (22) with (11).

Define $E= .05+3d/2+(B+X_0)/2-1$, an upper bound for the ordinary price before common-divisor savings. Indeed the exponent of the prefactor of Moving times (11) to the power $1/2$ is
$\sigma-2r-2\nu+K_0/2+H_0$.
The exponent of $D'U\sqrt{V'P_0}$ is
$\nu+r+3d/2-g$. Together these give $E+(\theta-.025)-g$. The Ramanujan term has further factor at most $\sqrt{T/(LP_0)}$. At small $g$ charge $g/2$ back for the second column. The ordinary branch is then bounded by $E-g/2$. The exceptional branch is at most

```math
E-g/2+\tfrac7{64}
 \left(2B+.05-\tfrac{31}8d+\tfrac{31}{16}g
                   +2K_0+.05-2H_0\right).                       \tag{12}
```

To check the auxiliary terms, the original ratio has numerator $C^2 V'$ of exponent $2B+.05-2\epsilon-g_2^*$, and one adds $2K_0+2\sigma+4\epsilon-2H_0$ using the second-column gain. Hence the upper bound in (12). Using a shorter $F$ or $J$ only lowers the result with the window costs of [Costs](../spectral/Costs.md). At large $g$ retain $E-g$ and add at most
$\tfrac7{64}(2B+.05-2d+g)$ for the fixed option $C^2/U$.

The [exact affine tests](algebra.py) verify the inequalities for every $B,X_0,d,g$ under (9), including both branches, with margins exceeding .00008 before the fixed losses. A preliminary guard $d-K_0>.075$ was false. Only .05017 is used and proved. The dyadic factors, additional colors, extra gcd windows, slot splittings and preimages use the [G39 size convention](../../g39/Spectral.md) with the first [annular estimates](../spectral/Costs.md). There are fewer than $10^6$ divisor, logarithm and fixed factors in each payment after the earlier separations. For the annuli only the divisor counts of the two residuals and the factorizations of the two products grow with the Fourier guard, at most four powers of the enlarged divisor bound. The other integers are bounded independently of it. An added exponent of $10^{-8}$ in the second square suffices. The return via the outside norm, earlier comparison errors and boxes is the same as in the last paragraph of [OffDiagonal](../../g39/OffDiagonal.md).

This gives a change in **which slots are eligible**. Without the numerical price and the arithmetic return it has no conclusion about a maximum. To reproduce the [algebraic part](algebra.txt), run `bash g41/verify.sh --quick` from the collection root.
