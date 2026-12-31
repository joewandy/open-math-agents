# A consequence of G32 alone

Fix an integer $X$ with $\log\log\log X\ge300$, all logs natural. A maximum is **safe** if every finite strictly increasing list of integers above one ending there, of length at least two and reciprocal sum one, has a successive gap at least three. It is **late attainable** if there is such an exact list, with no gap restriction, beginning at or above a third of this maximum. All counts use distinct integer maxima.

**Claim.** More than 26%, 32% and one third, respectively, of **all integers** in the closed intervals $[X,10X],[X,100X],[X,1000X]$ are safe and late attainable. Safety uses the existing G32 paper proof alone. Late attainability in this count uses the separate G28 estimate and its stated inputs.

## Saving smaller maxima

Say $z,z+1$ are omitted through $N$ if both are absent from **every** subset of the integers in $[2,N]$ having reciprocal sum one. Then all integers $M$ satisfying

```math
z\le M\le N,\qquad 1000M\le2718z                     \tag{1}
```

are safe. The two omitted maxima are impossible endpoints. For any other $M$ in (1), an exact list must have a term below $z$, because

```math
\sum_{n=z+2}^M 1/n\le \log(M/(z+1))<1
```

using $2.718<e$. Its last term is above the pair, so the two consecutive selected entries straddling the pair differ by at least three. This uses the endpoint and reciprocal sum of one list. Omissions through $N$ automatically apply to that list, even for $M<N$.

For every integer $N\ge X$, the last step of [G32 Forms](../g32/Forms.md), with [G32 Moments](../g32/Moments.md), gives an omitted pair through $N$ with

```math
z>.98N/6.0001>.1633N,\qquad z+1\le N.              \tag{2}
```

We use the location of the actual witness. The rounded $.16N$ in [G32 Theorem](../g32/Theorem.md) would lose the margin in this deduction.

## A disjoint count with exact rounding

For integers $T\ge0$, credit every integer in $[0,T)$ which is below $X$ or safe. We claim the number credited is at least $.335T$. This is immediate for $T<X$. At $T\ge X$ choose (2) for $N=T$. By induction at least $.335z$ are credited below $z$, including when $z<X$. Append the disjoint interval

```math
[z,\min(T,\lceil 2.718z\rceil)).
```

Its integers satisfy (1), even when $2.718z$ is integral. The number added is at least $\min(T-z,1.718z)\ge .335(T-z)$, since

```math
(1.718+.335)\cdot .1633=.3352549>.335 .
```

This proves the induction. Subtracting at most $X$ gives

```math
\#\{M\in[X,T)\text{ safe}\}\ \ge\ .335T-X.                 \tag{3}
```

No density assumption on the witness locations was used. [G33Count](lean/G33Count.lean) makes the implication from (2) to (3) precise, including (1) for the original ordered lists.

## Nonvacuity in integer counts

For each integer $Y\ge X$, the **first** bound of [G28 Reach](../g28/Reach.md), with the assumptions of [G28 Optimal](../g28/Optimal.md), bounds those lacking late attainability in $[Y,2Y)$ by

```math
1.02Y(1+\log H_+)/L,\qquad L=\log Y,\quad H_+=5\cdot10^{11}(L+1)(\log(L+1))^6 .
```

This uses $Y\ge2^{17000}$, which follows already from $L>10^{16}$. Here $1+\log H_+\le28+7\log(L+1)\le28+7\sqrt L$, so the loss is below $10^{-6}Y$. This bound concerns a **whole** doubling interval. For any $1<R\le 2^j$, cover $[X,RX)$ by all the consecutive complete doublings to $2^j X$. Subtract at most $10^{-6}(2^j-1)X$, even if the final doubling overhangs the interval. The resulting lower bounds from (3) are as follows.

| $R$ | $j$ | Lower bound for safe and late attainable, in units of $X$ | Original denominator in $[X,RX]$ |
|---:|---:|---:|---:|
| 10 | 4 | 2.349985 | $9X+1$ |
| 100 | 7 | 32.499873 | $99X+1$ |
| 1000 | 10 | 333.998977 | $999X+1$ |

Each exceeds its claimed fraction times the denominator, even for $X\ge100$ once the inputs hold. We counted no right endpoint in any numerator. A separate reconstruction using $.335(T-3X)$ instead of (3) and $10^{-4}$ instead of $10^{-6}$ also passes. This is a consequence of inspecting the earlier proof, independent of whether six groups work.
