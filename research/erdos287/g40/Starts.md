# One comparison for the possible first denominators

> This account describes the situation at G40. The [G41 comparison](../g41/compare/README.md) subsequently settled the sign at $a=8200$ on its analytic inputs. The $a=434$ case remains open here.

This is an application of the [frozen retained-row theorem](Core.md) at the two assigned maxima. It uses all the contacts of one graph, and can exclude an interval of starts even when the exact lift is unavailable at some of those starts. It does not evaluate that graph at the two maxima.

Let $r=2^{2^a}, N=42\cdot30^r,\ a=8200,434$. Put

```math
l=83N/250\quad(a=8200),\qquad l=279N/2000\quad(a=434).
```

These are integer reference starts. For the second, $279=3^2\cdot31$. Both $l$ and $N$ divide the grid multiplier $P$ of Core, since all their prime-power factors are below $\sqrt N$, including $3^{r+3}$. The earlier inputs of [G39](../g39/Theorem.md) and [G36](../g36/Theorem.md) respectively exclude a cover for a start below $l$. In the smaller case use the actual $.98/7.0001>.1395$, not its rounded lower bound. Both reference starts are strictly above $.139N$.

## A lower bound from the last missed pair

Use one set of retained rows over $[l,N]$. Let $Y$ range over unions of one legal mask per row in this **whole** interval. At this step there are no demands or endpoint conditions. For each $Y$, set

* $f(Y)=\min(Y\cup\{N\})$.
* $t(Y)=l$ if there is no adjacent pair of retained sites with both bits zero. Otherwise $t(Y)$ is **two plus** the greatest left endpoint of such a pair.

Define the integer

```math
T=\min_{Y:\ t(Y)\le f(Y)} t(Y).
```

There is always a trial, since $Y=\varnothing$ passes $t(Y)\le N$. The two quantities must be computed on the same masks.

**Lower bound.** Every covering exact list has first term at least $T$. Indeed its first term $m$ is at least $l$, and its restriction to the retained rows is legal. A missed retained pair cannot end at $m$, because $m$ is selected, and cannot start at or after $m$. Hence $t(Y)\le m\le f(Y)$. Omitting the second step past the pair would allow a start on its omitted right end.

**Exact grid converse.** If $t(Y)\le f(Y)$ and $t(Y)\le .37N$, use the start $m=t(Y)$. No selected retained term is lost. This start, if retained, is selected. Indeed $l$ is off the rows, and after a last missed pair a further retained zero would contradict its being last. Every internal retained edge at or after $m$ is covered. Apply Core on $[m,N]$. Thus whenever $T\le .37N$ it is precisely the earliest grid start at or above $l$ giving a cover. At a start satisfying the mass margin this cover lifts to an exact one with the same endpoints.

## An upper bound computable without the contact choices

For integer $u$ let $V(u)$ be the largest mass of any grid selection in $[u,N]$ containing $N$, without demanding $u$ or any coverage. Put $U=\max\{u: V(u)\ge1\}$. This ignores coverage **only for an upper bound**. Every exact list starts at or below $U$. Also $U\ge .36N$ by [the attained fixed endpoints](Assigned.md), and $U\le N/e+1<.37N$ by the integral upper bound. Every grid selection omits the forbidden set in [Lift](Lift.md), so the same upper mass calculation there gives

```math
U\le N\exp(-1-(\log y-102)/L).
```

The calculation applies at $U$ since the displayed bounds place its span inside the stated range. It uses only mass at least one on the grid.

To compute $V$, use **all** the rows through $N$ defined from $P$ before any deletions. Fill all off-row sites. Each row has only one prime $p$ left in its denominators after multiplication by $P$. If $d$ is the largest excess exponent of $p$ over its exponent in $P$ on the row, use the integers $p^d P/n$ reduced modulo $p^d\le N$. Keep the largest rational mass for each residue after each binary site decision. Use the zero residue in each row and sum. This computes $V$ in time polynomial in $N$, using for example $N!$ for common denominators. It also justifies polynomial pinning of power rows in [Separate](Separate.md) by adding forced-site requirements and a nonempty flag.

## A computable lower cutoff for repair

For $H_j=\sum_{i=1}^j 1/i$, compute

```math
C_0=\max\left\{v\in[l,N]: H_N-H_v\ge
                   1+\frac{H_{K_0}+2200}{H_N-1}\right\}
```

with $K_0$ from Core. The test uses rational arithmetic. Since $H_N-H_v\le\log(N/v)$, $H_{K_0}\ge\log y$ and $H_N-1\le L$, it ensures the exact lift. Conversely $\log(K_0/y)<36$ and $H_{K_0}<\log y+37$, so the right side is less than $1+(\log y+2238)/L$. Using $H_N-H_v\ge\log(N/v)-1/v$ gives

```math
C_0\ge\lfloor N\exp(-1-(\log y+2240)/L)\rfloor >.36N .
```

In particular the maximum exists. The upper bound on $U$ gives $U-C_0\le 2342 N/(eL)+1<863 N/L$, using $\log y>102$.

## Decision

* **If $T>U$**, every exact list ending at this maximum has a gap, regardless of where it starts.
* **If $T\le C_0$**, there is a covering exact list starting at $T$. In particular this is the earliest covering exact start, subject to the stated earlier exclusions.
* **If $C_0<T\le U$**, only starts from $T$ to $U$ still need the exact mass test. There are fewer than $863N/L$ such integers. Use [the sparse decision](Sparse.md) there. Failure of the simple comparison alone is inconclusive.

It suffices to compute $T$ up to $U$. The [separated test](Separate.md) on the graph for $[l,N]$ works with a trial start $m\le U$ by restricting each local mask to be empty before $m$, requiring $m$ if retained and imposing only edges at or above $m$. Every permitted trial gives $T\le m$, and the earliest $T$ gives a permitted trial when $T\le U$. Polynomially many trials cost the same order as one in the exponential bound. This is a comparison of two different optimizations. It never joins the row choices achieving $V$ to those achieving $T$.

[The G28 propagation test](../g28/b/Propagation.md) reached fixed points in a relaxation. Here the first sufficiently early feasible start has an actual return to exact mass. Unlike a test at a single prescribed start, a rejection $T>U$ would handle every start including the thin margin. The current argument establishes neither inequality at either assigned cap.
