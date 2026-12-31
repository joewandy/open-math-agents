# One common sample with genuine zero-one multipliers

**Paper result about the comparison method.** The [projection construction](model.md)
assigns a different random score to each label. Here one can use the same
score and literally multiply by zero-one variables for all labels at once.
There are still no contacts. All orders of intersection obey upper factors
of the indicated form on the short space. We retain the mixed first
moments with a long coordinate as well. The range for the smaller pair
cost is narrower here.

Take $k\ge3$, the labels with contacts of [the projection model](model.md),
$\delta=.0095,\ 0<\rho\le\delta,\ \rho\le\lambda\le.5$.
Write $V$ for the space of real functions in $L^2([0,\rho]^k)$
supported on $\sum t_i\le\delta$. Include it by zero extension in
$\mathcal H=L^2([0,\lambda]^k)$. Write $D_J f$ for the marginal
integrating out every coordinate in $J$, and $D_i=D_{\{i\}}$.
There is a single linear isometry $Z$ from $\mathcal H$ into a real
probability $L^2$, and events with indicators $I_i$ on that same
probability space. Write $I_J=\prod_{i\in J} I_i$. We obtain

```math
\begin{split}
   I_i I_j&=0\quad\text{on every contact},\\
   \mathbb E[I_i Z(f) Z(h)]&=\langle D_i f,D_i h\rangle
                      &&(f\in V,\ h\in\mathcal H),\\
   \mathbb E[I_J Z(f) Z(g)]&=q_J\langle D_J f,D_J g\rangle
                      &&(f,g\in V,\ J\ne\varnothing),\\
   0&\le q_J\le R^{|J|-1},\qquad q_{\{i\}}=1 .
\end{split}                                                        \tag{1}
```

Two regimes suffice.

* $R=3.72$ with no bound on $k$.
* $R=3.425,\ \rho\le10^{-13},\ M_k=k\log k/(k-1)\le339$.
  This includes all $k\le2^{489}$ by the [log bound](README.md).
  The construction even has $\sum I_i\le12$.

Thus higher intersections priced by these upper factors on the short
simplex are compatible with the absence of a single desired pair.
This includes common multipliers for signed tests. For example the
identity for $J=\{i,j\}$ holds bilinearly for all $f,g$ at once.
The multipliers themselves have no asserted relation to residues of a
single integer. Nor does (1) prescribe moments on two long arguments or
the products of more than two scores.

## A signed expression that becomes positive after restriction

Write $U=[0,\rho]^k$. On $L^2(U)$ let $E_i$ integrate out $t_i$
and lift the result constantly in that variable. Thus $E_i=\rho\Pi_i$
for commuting orthogonal projections $\Pi_i$. Write $E_J=\prod_{i\in J}E_i$,
including $E_\varnothing=1$. Then
$\langle f,E_J g\rangle=\langle D_J f,D_J g\rangle$.
Use the random arc $S$ of circumference 3.72 and length one, with
$\Pr(i\in S)=\tau=1/3.72$. Put $a_j=1$ in the first regime.
In the second take

```math
a_j=(12)_{\underline{j}}/12^j
```

with falling factorials, zero past 12. Given the arc, define the
following operators as quadratic forms restricted to $V$ for each
$J\subseteq S$,

```math
B_J^S=\sum_{I\subseteq S\setminus J}(-1)^{|I|}
              a_{|I|+|J|}\,\tau^{-|I|-|J|} E_{I\cup J}.             \tag{2}
```

For $L\subseteq S$ inclusion and exclusion give

```math
\sum_{L\subseteq J\subseteq S} B_J^S
                      =a_{|L|}\tau^{-|L|} E_L\big|_V.             \tag{3}
```

Indeed the combined coefficient at each strict superset cancels in
pairs by toggling one extra label. For $L=\varnothing$ these
operators therefore add to the identity. In the first regime (2)
factors on the entire box as the product of $E_i/\tau$ on $J$
and $1-E_i/\tau$ on $S\setminus J$. These commute and are
positive, since $\rho<\tau$.

In the second regime such a direct positivity argument on the box can
fail. Set $j=|J|\le12$, $T=\sum_{i\in S\setminus J}E_i$,
$A=12\tau$. The operator before restriction is

```math
a_j\tau^{-j} E_J r_{12-j}(T),\qquad
    r_m(x)=\sum_{l=0}^m(-1)^l {m\choose l}
              \frac{\prod_{u=0}^{l-1}(x-u\rho)}{A^l}.
```

To see this, split the full box space by the joint eigenspaces of the
commuting projections. On a component with exactly $s$ of the
remaining projections on, $T=s\rho$. Summing $E_I$ over those
$I$ of size $l$ gives ${s\choose l}\rho^l$. The falling
factorial of $12-j$ in $a_{j+l}/a_j$ gives precisely this
polynomial.

For $f\in V$, put $u=\prod_{i\in J}\Pi_i f$ and consider
$\langle u,r_{12-j}(T)u\rangle$, which has the requisite sign
if nonnegative. After $s$ applications of $T$ to $u$, the
support is in $\sum_i t_i\le\delta+(j+s)\rho$.
 Hence the
span of the first $13-j$ vectors including $u$ is supported on
$\sum_i t_i\le\delta+12\rho$. Compress $T$ to this
finite-dimensional span. Powers through degree $12-j$ on $u$ are
unchanged by induction. On this span $T$ as a quadratic form lies
between zero and

```math
(\delta+12\rho) M_k\,1.
```

Indeed it is at most the sum of all $k$ integrated squared
marginals. Apply the weighted Cauchy argument of [the group
bound](README.md#two-bounds-on-the-off-diagonal-terms), extending
by zero off the box. Thus it suffices to check $r_m(x)>0$ up to
$x=(.0095+12\cdot10^{-13})339$ for $m\le12$, by diagonalizing
this compression. This step does not require a simultaneous eigenbasis
for the projections after restriction to the simplex.

Direct expansion by Pascal's rule gives

```math
r_0=1,\quad r_1=1-x/A,\quad
 r_{m+1}=(1+m\rho/A-x/A)r_m-(m\rho/A)r_{m-1}.
```

For example the two identities
$r_{m+1}(x)=r_m(x)-(x/A)r_m(x-\rho)$ and
$r_m(x)-r_m(x-\rho)=-(m\rho/A)r_{m-1}(x-\rho)$
give this recurrence using
$(x/A)r_{m-1}(x-\rho)=r_{m-1}(x)-r_m(x)$.
Here $1-x/A>.0016$ and $12\rho/A<4\cdot10^{-13}$.
Starting at $m=0$, induction gives
$r_{m+1}\ge .0001r_m>0$ up to $m+1=12$. This proves positivity
for (2), including zero operators for $j>12$.

## Realizing all measurements together

After sampling $S$, choose $J\subseteq S$ with any positive
conditional probabilities $\pi_{J,S}$ on the indices with a
nonzero operator and no others. Use $I_i=1_{i\in J}$.
On this event define the short score by

```math
Z_0(f)=\pi_{J,S}^{-1/2} W((B_J^S)^{1/2} f),
```

using an independent Gaussian linear isometry as in [the projection
model](model.md). The square root is taken on $V$, where the
operator is positive. Formula (3) proves that $Z_0$ is isometric
and has all the claimed short products with

```math
q_L=a_{|L|}\tau^{-|L|}\Pr(L\subseteq S).
```

For nonempty $L$ use $\Pr(L\subseteq S)\le\tau$.
Each successive ratio after $a_1$, while defined, is at most one
in the first regime and at most $11/12$ in the second. This gives
the desired bounds since $(11/12)/\tau=3.41<3.425$.

To keep the common long projection as well, define
$P_i(D_i f)=I_i Z_0(f)$ for $f\in V$.
The first marginal makes this well-defined and isometric. Its domain
extends to the entire space of $F_i$ used in the group test. Indeed
functions supported off the boundary of the smaller simplex are dense
there. A function supported where $\sum_{j\ne i}t_j\le\delta-\eta$
is the integral of its lift using the normalized indicator of
$0\le t_i\le\min(\eta,\rho)$. Hence the pair identity gives

```math
\langle P_i F_i,P_j F_j\rangle
    =R' c_{ij}\langle F_{ij},F_{ji}\rangle,\quad
            R'=a_2/\tau,\quad c_{ij}=\Pr(i,j\in S)/\tau,
                  \quad i\ne j .
```

For $P=\sum_i P_iF_i$ and $u'=\sum_i T_i F_i$, with
$T_i F_i=1_{t_i\le\lambda}F_i$, we have $\|P\|\ge\|u'\|$.
The Jensen calculation in [the projection model](model.md) uses only
the Gram matrix just obtained. In the first regime $R'\tau=1$.
In the second $R'\tau=11/12$ and
$(1-R'\tau)\delta M_{k-1}\le.0095\cdot339/12<.269$
while $1-\lambda-R'(1-\tau)\rho>.499$.
Moreover $\langle P,Z_0(f)\rangle=\langle u',f\rangle$
for every short $f$. Therefore on the span of the short scores and
the $P_i F_i$, the map $Z_0(f)+P\mapsto f+u'$ is contractive.
Take its continuous extension $C$ to the closed span. The same
construction

```math
Z(h)=C^*h+W_0((1-CC^*)^{1/2}h)
```

using independent noise is isometric. For $f\in V$ the vectors
$Z(f)$ and $Z_0(f)$ have inner product $\|f\|^2$ and the
same norm, so they agree. The mixed identity now follows by pairing
$P_i(D_i f)$ with $Z(h)$. This proves (1).

This construction gives a limitation on any test based solely on
these data. It gives no arrangement of actual primes and no
counterexample to either arithmetical statement.

## Verification boundary

The finite inversion verifies (3) and
the averaging, the scalar recurrence
proves the stronger ratio $1/625$, and the [compression
proof](../powercut/README.md) handles the alternating operators
for commuting scaled projections. The combination
uses the supplied support and quadratic estimates and a finite law.
The explicit arc, continuous simplex estimate, common score construction
and extension using independent noise are arguments on paper.
