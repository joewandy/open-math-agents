# Assigning the factors after the short length is known

We use the distribution argument in [G23](../g23/weighted/distribution.md). Its two types of sums take a divisor split into two or three factors. A factor is a product of prime slots. The question here is whether all needed splits exist, with no change in the signed coefficient or in the residues being counted.

Write lengths as logarithms to base $X$. Put $A=.9236,\ B=1.9236,\ E=1.9152875$. For a level $b$ define

```math
u=\min((B-2b)/3,(256E-624b)/551),\qquad \tau=u+A-2b .
```

Rounding $u$ down is allowed, with $\tau$ recomputed. Write $W$ in this file for the first capacity, unrelated to the fixed modulus. For Type II we require **for each** $W$ in the appropriate interval an assignment of the slots to three places so their totals $s,d,f$ satisfy

```math
s\le W,\quad d\le u,\quad f\le A-b-W,\quad d+f\le b-W.         \tag{1}
```

The fourth test is a shared capacity. We keep the separate short sieve divisor out of the slots. As in G23 its length of at most .000004 is charged after (1).

## A completion rule

Write $S,D,F,G$ for the remaining capacities, initially the four right sides above. At every step $D+F=G+\tau$. For a list of items call the two-bin test at $L$ the requirement that each item, doubled and added to all its predecessors, is at most $L$. It suffices for two bins of total capacity at least $L$, since whenever the next item does not fit in one it fits in the other.

Suppose the capacities remain nonnegative, the remaining items satisfy the two-bin test at $S+G$ and **one** of the following holds.

1. All remaining items are at most $\tau$.
2. $S\le\tau$.
3. $D\le\tau$.
4. $F\le\tau$.

Then the packing can be completed. As soon as $G\le D$ or $G\le F$ use the two-bin rule at $S,G$. This includes cases 3 and 4 by the invariant. Otherwise $D,F>\tau$. In case 1 the next item fits in the middle bin. In case 2 it fits in one of the two last bins since $D+F\ge G+S$. In both cases the shared bound is respected since each individual capacity is less than $G$. The hypothesis is preserved. See [completion](lean/G35Pack.lean).

We also use a version where a prefix has an assignment to the three individual capacities and **the entire list** passes the two-bin test at $b$. Execute the plan in original order until $G\le D$ or $G\le F$. If this occurs, use just the two-bin rule. Until then every planned step fits the shared bound. Thus if the tail after the plan has items at most $\tau$, it can always be completed. This is the variable-excess version of [G22](../g22/triple/packing.md), checked in **guide** in the same Lean module.

## Direct marked test

Use the exact labelled cells, $z=4/68$, and coefficients of [G23](../g23/weighted/count.md). For each cell retain its previously proved level as an option. We test some additional values $b$ from .480 through .578, in the order in [cover.hpp](cover.hpp). A higher level is used only if the sum of the upper endpoints of the marks plus $z$ is at most $b$. For Type I require a partition of the upper endpoints into totals at most .185 and .405. After marks the remaining long Rosser slots pass the two-bin test at $b-t$, where $t$ is the true sum of the marks. Indeed for the upper sieve the first and subsequent odd positions have coefficient three in the support condition. Each even position follows a tested one of at least the same size. For the lower sieve the even positions are tested and the initial slot passes by $2z\le b-t$ whenever a nonzero lower term is used. Thus the Type I partition extends. Reserving the difference between .405 and .406 for the short divisor is sufficient. This argument **does not require** the concatenation of the marks and the tail to pass one two-bin test.

For Type II assign each labelled mark to a place, writing $[s_-,s_+],[d_-,d_+],[f_-,f_+]$ for sums of its lower and upper endpoints in each place. Discard the assignment if $d_+>u$. Put

```math
L=s_+,\qquad H=\min(A-b-f_+, b-d_+-f_+).
```

On $[L,H]$ the marks fit even the shared bound. The four completion tests give the following closed subsets of this interval.
* Use it all if $\tau\ge z$ or $u-d_-\le\tau$.
* Otherwise use the parts with $W\le \tau+s_-$ or $W\ge A-b-f_--\tau$.

The first option supplies case 1 or 3. The second supplies case 2 or 4. The residual test is at $S+G=b-t$. A cell is accepted when the **union** over all assignments contains $[0,1/3]$. The same marks can go to different places in different length ranges. All tests use lower and upper endpoints from the very same labelled intervals.

The [separate Python check](audit.py) forms and sorts the union directly on every raised cell in the trace. It also checks the Type I condition and recomputes all old levels, so the search method and its stopping choices need no optimality assumption. It uses integer units of $1/(68\cdot20\cdot10^5)$ as in G23. The [result](price.txt) has 145272 raised cells with three marks, 133030 with four and 27339 with five. The remaining cells use G23 unchanged.

## Reversed count on a whole product

The same-group estimate has a correction where one label is a composite with factors in specified bins. In a profile with one or more occurrences in bins

```math
4,\ 8,\ 9,\ 10,\ 11,\ 15                          \tag{2}
```

designate the first such occurrence in the sorted, labelled list for the short prime. Keep the remaining product, including every other occurrence in the same bin, as the long variable. Use level $b=.560$ in place of .553 for these profiles. Other profiles keep the original smallest factor and level .553. This choice is fixed **before** doing any count for that profile.

Use $W=\nu-\theta-.000002$ as in G23, where $\nu$ is the short prime length exponent and $\theta\in[0,.019]$ is the auxiliary exponent. For bin $j$ allow $\nu$ to range from $j/68-.00001$ to $(j+1)/68+.00001$. This covers changes from using $x\in[X,10DX]$ and shortening boxes, since $\log(10D)/\log X$ and all relative exponent perturbations are below $10^{-7}$. In particular $.055<\nu<.24$. The [endpoint check](switch_mass.py) puts $W$ in

```math
[.036,.0835]\quad\cup\quad[.0985,.1765]\quad\cup\quad[.187,.241].       \tag{3}
```

There is no claim about the gaps. See the counterexample to using the first factor for this particular packing test.

In units of $10^{-6}$, $b=560000,\ u=255668,\ \tau=59268$. It suffices to pack the first eight decreasing upper Rosser slots into the three individual capacities. Pad by zeros if needed. The ninth and all later slots are at most $b/11\le\tau$, by the odd prefix test at position nine. The whole list passes the two-bin test at $b$. Thus **guide** applies.

Here are details of the finite real covering check. Subdivide (3) in widths of 500 units, using the lower endpoint for the first capacity and the upper endpoint in the third. Start the eight variables in $[0,b]$. Tighten lower endpoints by order. At each odd position $i$ numbered from one, for every $j=0,\ldots,i-1$ use

```math
p_i\le \frac{b-\sum_{a=1}^j L_a}{3+i-1-j}
```

rounded up to whole units, since $p_{j+1},\ldots,p_{i-1}\ge p_i$. Tighten upper endpoints by order. Reject an empty box. If the upper endpoints above $\tau$ fit by trying all placements, so do the corresponding real slots. All remaining slots have size at most $\tau$, so the same prefix lemma works even if fewer than eight are packed. Otherwise bisect a widest unresolved interval at an integral midpoint and retain both closed children. A box of width at most one which cannot be certified would be a failure.

The independent [Python proof](verify_switch.py) checks all 359 capacity subintervals in 79257 nodes. The C++ search uses the same sufficient bounds, with an early failure on an impossible lower list or a node cap. Both agree on the required windows. The [logged proof](result.txt) uses the Python calculation, which needs no inference from a failed search. See [Prices](Prices.md) for how these placements are used.
