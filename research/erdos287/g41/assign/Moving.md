# Changing the shared length while keeping all the roots

This is a second paper calculation, with the [first estimate](../spectral/Costs.md) as a point of comparison. Its use of the arithmetic of the two columns is different. The analytic inputs are as there. The length conditions here are sufficient for the separated Type II sums of [the G39 signed test](../../g39/marks/Distribution.md). All affine forms, endpoints, short coefficient truncations and regularity requirements of that proof remain in force. Write $x$ for its running endpoint and $E_a=\exp((\log x)^a)$. This proof uses the same explicit size guards and the first and second Poisson cutoffs of [G39](../../g39/Spectral.md). No asymptotic rate with an unspecified onset is sufficient here.

## Two choices of divisor

The auxiliary modulus $q_{\rm all}$ is squarefree and at most $x^{.025}$. In the application all its prime factors are at most $x^{10^{-12}}$. Split it as $q d_i$ with respective lengths $Q=x^\sigma,\ D=x^\epsilon$, where $i$ will be the column number. Set $\theta=\sigma+\epsilon$. Include the class and the individual root choice on $q$ in the first Cauchy indices, and keep the modulus $d_i$ and its own targets inside. The choice of split may be an arbitrary deterministic function of the modulus. The full coefficient can depend jointly on both pieces and all the labels. It must remain independent of the main factors. In the inner quadratic expression the two $d_i$'s generally differ. All lengths here allow the same dyadic constants and $E_{.021}$ factors on the short and long variables as G39. Use lower endpoints for dyadic modulus exponents.

Write $N=x^\nu,\ M=x^{1-\nu},\ S_0=x^s,\ S=S_0Q,\ R=x^r$ for the short, long, main shared, full shared and remaining main lengths. Let $.05\le\nu\le1/3$. The shared main modulus is $s_0$. Each remaining main product has an ordered set of prime slots. On the **first** copy choose a subproduct of exponent $d_1^*$, on the **second** choose one of exponent $d_2^*$. A slot is allowed on both copies, even though it is assigned just once in the initial coefficient. Write

```math
d=d_1^*+d_2^*,\quad A_i=x^{d_i^*},\quad A=A_1A_2,\quad
 \xi=s+r,\quad \beta=\nu-\sigma+r,\quad
 B=\beta+\theta-.025,\quad X_0=\xi+\theta-.025.
```

In particular the capacity on $d$ is on the **sum**. For a surviving large block require

```math
\begin{gathered}
 s+\sigma\le\nu-.000001,\qquad X_0\ge .47499999995,\quad B\le .57452,\quad d\le.342,\\
 2B-d\le .89982,\qquad 2B+3d\le1.89982 .                         \tag{9}
\end{gathered}
```

We take the shared modulus on the main side to be the same in the two copies. Column-specific choices of its complement occur only after the first square. The four exponents $B,X_0,d,\theta$ here do not denote denominators, sieve counts or test functions.

## The first square

Use the color separation of [Preparation](../../g39/Preparation.md). First give separate colors to $s_0,q,d_i$, and the remaining main product. As usual keep only squarefree products, and restore disjointness by averaging with the inverse probability. The allowed individual prime counts and dyadic boxes pay $E_{.034}$ as before, even with eight colors. A main slot which is itself a product with an arbitrary bounded coefficient, such as the short sieve divisor, stays intact. For $s_0,q$ and the long variable take the square of [Columns](../../g39/Columns.md), keeping its class splitting and scaling of the long variable. Then $SRD=x^{X_0+.025}<x^{.600}$, $SRD/M<x^{-.06}$ and $S/N\le x^{-.000001}$. The norm of the outside weights is at most $MS E_{.04}$, with the refined long norm there. The inner scale is $R_* = MN^2/S$.

Write $s'=s_0q$, $r_i$ for the unshared main product and $\Delta=(r_1d_1,r_2d_2)$. At $\Delta$, the two target values may be different. For each prime of $h_0=s'\Delta$ write $v_1,v_2$ for the corresponding targets after scaling, both units. The actual means in (11) now use $n_2\equiv v_2\bar v_1 n_1\bmod h_0$, by multiplication of the two congruences. In particular $s'\mid n_1-n_2$. No appeal to $h_0\mid n_1-n_2$ is made. The mixed and constant means are unchanged. Here and throughout this paragraph replace $R$ by $RD$ in the counts of complete unshared products.

For the discard estimates one must allow $h_0>N$. At fixed $\Delta,s',n_1$ enumerate the target choices on $\Delta$, at most $(k+1)^{(\log x)^{.03}}$ per column. There are $O(1+N_1/h_0)$ choices of $n_2$ and $O(M_1/h_0)$ of the extended long variable, since $S\Delta/M$ is power small. For a fixed triple of physical variables the possible divisors on the unshared side divide the product of all the nonzero affine tests on $mn_i$. The same cardinality truncation as in Preparation bounds their number by $E_{.034}$. Thus the relative cost of $\Delta>E_{.07}$ is bounded by

```math
E_{.05}\sum_{E_{.07}<\Delta\ll RD}
       \left(\Delta^{-2}+(S/N)\Delta^{-1}\right).
```

Constants and the bounded range factors are included in this allowance. The same estimate covers the restoration of the actual mean, using the $(RD)^2/\Delta^2$ bound at fixed intersection and the mean factor $M_1\Delta/(S(RD)^2)$. The diagonal and common-prime deletions use only $s'\mid n_1-n_2$ on actual terms. For restoring the means, first discard large intersections. At small intersection, if $p\mid(n_1,n_2)$, $p\nmid h_0$, use $N_1/p$ and $1+N_1/(p h_0)$ for the two counts. The extra relative price from the one is at most $E_{.09}(S/N)(1+\log x)^2$ after harmonic summation, still power small. The diagonal restoration uses the original harmonic estimate. For the cancellation of the remaining means the matrix of compatible pairs is a permutation of residue classes, with the same norm bound. Character orthogonality adds one factor of modulus one per character. The two columns' other unit masks are still separate. Hence [the character comparison](../../g39/Columns.md#cancellation-with-the-correct-modulus) and the restoration costs there still apply.

## The two choices in the remaining square

Fix the small intersection, its allocation and target residues, and strip it from both unshared products. In this paragraph let $d_i$ denote the remaining auxiliary factors. Write $a_i b_i$ for the remaining main product, $a_i$ comprising the chosen slots after stripping. All four main factors and both auxiliary factors are disjoint. Enforce **new disjoint colors** on the now stripped factors $a_1,b_1,a_2,b_2$ by averaging after opening the first square. This also makes $a_1,a'_1$ disjoint from $a_2,a'_2$ across the later square. Within a color, no disjointness of the two copies is assumed. The remaining length changes and enumeration of intersection allocations each cost at most $E_{.09}$. The same holds if a product slot was stripped, since its deleted part is fixed before separation of the remaining slots. Only the fixed allocation is used when applying Cauchy.

Set

```math
t=(n_1-n_2)/s',\quad K=N/S,\quad H=R^2D^2 S/M,\quad
 c=n_1b_2,\quad z=n_2b_1,\quad a=a_1a_2,\quad D_0=d_1d_2.
```

The indices $t$ and the nonzero Poisson frequency $h$ have scales $F\le K,J\le H$ with the earlier endpoint allowance. The combined modulus is $\mathcal L=s'\Delta a b_1b_2D_0$. To get its class divided by $\mathcal L$, begin with the two main fractions of [the CRT identity](../../g39/OffDiagonal.md#signed-identity), assigning the whole $\Delta$ to the first column at its default target $\alpha=\mathfrak a$. The fractions are

```math
\alpha/(\mathcal L n_1)+
 \alpha t\,\overline{\Delta a_1 d_1 z}/(a_2d_2 c).
```

Correct the first target at $\Delta$ to its actual value and at $d_1$, the second target at $d_2$, and the common target at $q$. Each correction at a modulus $p$ among these four is
$(v-\alpha)\overline{(\mathcal L/p)n_i}/p$ with the appropriate column and target. This enforces both classes on the intersection by compatibility. For the phase multiplied by $h$, freeze $j=h\bar a\bmod q\Delta D_0$. Now every correction depends only on outside data. The small first fraction is removed as in OffDiagonal, since $\log_x H=B+X_0-.95<.20$.

Put $h=ja+D_0 k'$. In the second fraction the term from $ja$ becomes
$\alpha t j\,\overline{\Delta d_1 z}/(d_2 c)$ modulo one. The remaining phase is

```math
\alpha t k'\,\overline{\Delta a_1 z}/(a_2 c).
```

These cancellations require no inverse of $d_2$ modulo $c$ or of $d_1$ modulo $z$. All restrictions on $a_i$ are its color, own slots, disjointness from fixed factors and the unit tests with its own $n_i$. The latter are exactly imposed by the displayed inverse, together with the disjointness already enforced and the outside condition $(z,c)=1$. Thus the separated coefficient on $a_1,a_2,h$ and the indicator of this residue are independent of the decomposition of $c,z$. All other weights, including any dependence of auxiliary labels on the shared factors, can be bounded outside **before** opening the second square.

For fixed $t$, the shared $q$ divides $(n_1-n_2)/t$ and has only divisor-cost multiplicity, determining $s_0$. Count the two $d_i$ and the choices of $j$. The pre-Cauchy record bound is $QD^4N^2R^2/A$ up to losses. Indeed $N^2/|t|+O(N)$ counts the short pairs, $R^2/A$ the two outside main factors. For fixed $t,q,d_i,j,c,z$ the multiplicity costs only divisor powers. The analogue of (14) has prefactor

```math
\frac{QD^4N^2 R^2}{A R_*^2}
       \left(\frac M{R^2D^2S}\right)^2=\frac{Q}{A R^2N^2}.
```

The nonnegative enlargement keeps all $j$ and the same smooth complete rectangle of lengths $C=NR/A_2,\ D'=NR/A_1$. Split dyadic factors so these are true bounded-ratio rectangles up to the stated losses.

At equal $j$, set $a'=a'_1a'_2,\ g_i=(a_i,a'_i),\ G_0=g_1g_2=(a,a')$. Summation on the full $j$-range imposes exactly $q\Delta D_0\mid h a'-h'a$. Zero determinant pays all $QD^2$ choices of moduli and the proportional count $AJ$ times losses. Thus its relative bound is $Q^2D^2KH/A\le x^{2B-d-.90}$. At nonzero determinant the new complete phase is

```math
e\!\left(n\,\overline{u z}/(v c)\right),\qquad
 u=\Delta a_1 a'_1/g_1,\quad v=a_2a'_2/g_2,\quad
 n=\alpha t(ha'-h'a)/(D_0 G_0).                                   \tag{10}
```

Indeed $k'a'-(h'-ja')a/D_0=(ha'-h'a)/D_0$. First combine the denominators $a_2c,a'_2c$ using their least common multiple, then cancel $g_1$ within the inverse. Disjoint colors ensure $(u,v)=1$. The condition on the free variables is exactly $(uz,vc)=1$. This cancellation, including the **second** gcd, is needed for the next bound.

Continue with the [norm and trace argument](Reduced.md).
