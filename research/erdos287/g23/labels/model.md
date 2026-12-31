# A simultaneous projection model with no contacts

Use the labels from [the group test](README.md), but allow arbitrary
real positions and every pair at distance between 1 and $e$ as a
contact. In this model **no group inequality is required**. We show
that the following three types of information can hold simultaneously
for all functions in the indicated real Hilbert spaces, with no
active contact.

1. Within each label the norm and every inner product of the weighted
   tests agree with the simplex prediction.
2. Projection on the common test space has all the prescribed mixed
   inner products up to length $\lambda$.
3. The bilinear form for two distinct labels equals the ideal mixed
   simplex integral times a scalar in $[0,R]$ depending only on the
   two positions. In particular every positive such integral is at most
   the prescribed multiple, and a negative integral gives no positive
   contribution.

Precisely, take the space of $F_i$ at each label from the group
test, with $0<\rho\le\delta$, and let $\mathcal H$ be the common
$k$-variable $L^2$ space containing all $T_iF_i$ where
$T_iF=1_{t_i\le\lambda}F(t_{-i})$, $\rho\le\lambda$.
We will realize linear maps $P_i$ and $Z$ into one probability
space's real $L^2$. The $P_iF$ are model scores on active labels.
They are allowed either sign, as in a projection test. Each $P_i$
and $Z:\mathcal H\to L^2$ is an isometry, and

```math
\langle P_iF_i,Zf\rangle=\langle T_iF_i,f\rangle,\qquad
 \langle P_iF_i,P_jF_j\rangle
      =R c_{ij}\langle F_{ij},F_{ji}\rangle \quad(i\ne j).
```

Here $0\le c_{ij}\le1$. We do not assume the maps arise from
multiplying a common polynomial by an actual prime indicator.
In particular we impose neither a pointwise product rule on $Z$
nor higher moments of the scores.

## An explicit construction and its condition

Choose $S$ by a uniform interval of length one on a circle of
circumference 3.72, keeping all the labels inside, as in the
earlier scalar obstruction.
There are finitely many possible subsets, and no contact has both
ends in one of them. Write $\tau=1/3.72$,
$c_{ij}=\Pr(i,j\in S)/\tau$.
Let $W$ and $W_i$ be independent centered Gaussian linear
isometries from the common and individual Hilbert spaces into the
$L^2$ of an auxiliary probability space, independent of $S$.
For example take independent standard normals indexed by countable
orthonormal bases and use mean-square convergence. Define

```math
P_iF_i=\frac{1_{i\in S}}{\sqrt{\tau}}
 \left(\sqrt R\,W(v_i)+\sqrt{1-R\rho}\,W_i(F_i)\right)
 \qquad(R\rho\le1).
```

The asserted norm, support and distinct-label inner products are
immediate from $\|v_i\|^2=\rho\|F_i\|^2$ and the Fubini formula
in the group note.

For $P(F)=\sum_i P_i F_i$, Jensen's inequality gives

```math
\|P(F)\|^2
 = (1-R\rho)D+\frac R\tau\mathbb E_S\Big\|\sum_{i\in S}v_i\Big\|^2
 \ \ge\ (1-R\rho)D+R\tau(\rho D+X).
```

By the simplex bound the last expression majorizes
$\|\sum_i T_iF_i\|^2=\lambda D+X$ whenever $R\tau<1$ and

```math
(1-R\tau)\delta M_n\le1-\lambda-R(1-\tau)\rho .            \tag{1}
```

For $R\tau\ge1$ instead use $X\ge-\rho D$. It suffices then
that $1-\lambda-(R-1)\rho\ge0$.

It remains to supply the **same** isometry $Z$ for every function
and label. On the range of $P$ put $C P(F)=\sum_i T_iF_i$.
The norm bound just proved makes this well-defined and contractive.
Extend by continuity to the closed span. Add a fresh independent
centered Gaussian isometry $W_0$ on $\mathcal H$, and put

```math
Z f=C^* f+W_0((I-CC^*)^{1/2} f).
```

The two terms are orthogonal. The square root exists by positivity and
the norm bound. Their squared norms sum to $\|f\|^2$, and the second
term is orthogonal to every $P_i F_i$. This gives the desired mixed
products. The realization uses no compactness across choices of score.
For a finite family of step functions the whole construction reduces
to elementary finite dimensional linear algebra. Independent symmetric
signs with orthonormal coordinates can replace the Gaussians.

## Sizes

Take $\delta=.0095$, $R=3.425$. The following ranges satisfy (1).
The conversion from $M_n$ uses the same logarithm bound as in the
[group test](README.md).

| Bounds on $\lambda,\rho$ | Sufficient $M_n$ | Through $k$ |
|---|---|---|
| $.5,.0095$ | $632$ | $2^{911}$ |
| $.48,10^{-13}$ | $690$ | $2^{995}$ |

For $R\ge3.72$ it suffices to have $\lambda\le.5,\ R\rho\le.5$
without restricting $k$. This includes a price of four and the two
coordinate cutoffs in the table. Thus changing the individual
functions does not by itself remove the obstruction at these rates.

The finite calculation checks the vector
bound and arithmetic via an explicit lift in Lean. The extension to
all test functions above uses Hilbert space operations on paper.
The calculation does not assert that the active labels are primes
or that any single integer generates their values. It addresses the
simultaneous projection and norm data. To use additional pointwise
identities, intersections at higher order, or the coherence of actual
arithmetic progressions would change the problem.
