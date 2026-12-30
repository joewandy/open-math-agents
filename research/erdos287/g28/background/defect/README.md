# Exact sums with few missed pairs

This is a G23 paper theorem for review about the original Erdős 287. Its point is to separate the problem of hitting one **exactly** from the problem of covering every pair. It applies over the entire range $\log N\ge4800$ in a central interval of endpoint ratios. It uses no hypothesis about the existence of any initial set of denominators.

Let $N,m,b$ be integers,

$$
 L=\log N\ge4800,\quad \ell=\log L,\quad .99N\le b\le N,\quad
  1.04\le h=\log(b/m)\le1.92,\quad I=[m,b]\cap\mathbb Z .
$$

In particular $.13N<m<.372N$. All logarithms are natural. Count a **missed pair** at $x$ if $x,x+1\in I$ are both unselected. The two ends of $I$ may be free. A run of $r\ge1$ omissions counts $r-1$ missed pairs, also at the boundary. Write $R$ for the sum of the reciprocals of selected sites.

## Result

Put $K=5\cdot10^{11} L\ell^6$, so $K\le L^6$. Define

$$
 \begin{aligned}
 F&=\{x\in I:p\mid x\text{ for some prime }p>1.47 N/L\},\\
 Y&=\{x\in I:p\mid x\text{ for some prime }p>N/K\},\\
 X&=\{x\in I:q\mid x\text{ for some prime power }q=p^a>\sqrt N,\ a\ge2\}.
 \end{aligned}
$$

The sets $X,Y$ are disjoint. Prescribe any selection or omission on **every** site of $Y$ subject only to the row condition

$$
 \sum_{j:\ pj\ \mathrm{selected}}1/j\equiv0\pmod p
                  \qquad(N/K<p\le N,\ p\ \mathrm{prime}).
$$

This includes the empty selection. Let $d$ count pairs of adjacent prescribed omissions.

**Extension theorem.** There exists a subset of $I$ with $R=1$, agreeing with every prescription, omitting $X$ and missing at most

$$
                       d+600\,N/L^2                                      \tag{1}
$$

pairs. Either or both endpoints may be required selected if outside $X$ and compatible with the prescriptions. The same holds if either or both are required omitted, allowing two more missed pairs, provided the prescriptions are compatible.

**Consequences.** The row condition is necessary by multiplying the reciprocal sum by $p$ and reducing modulo $p$. Thus if $D$ is the minimum missed pair count over all exact sums on $I$ and $d_*$ the minimum over the prescribed rows alone, then

$$
               d_*\le D\le d_*+600N/L^2 .
$$

This also holds with endpoints required selected if the endpoint hypotheses are satisfied and both minima are taken with those requirements. For instance one may use $N=b=30^a,\ m=N/3$, with $a$ large enough. Both ends then divide the least common multiple through the square root.

For free endpoints let $P(Z)$ count the neighboring pairs contained in $Z$. The [single prime exclusion](../alternate/README.md#why-we-can-use-the-same-prime-several-times) forces omission of $F$ even for the row test. Omitting all of $Y$ gives

$$
 \begin{split}
 P(F)\le d_*\le P(Y)&\le40(1+\log K)^2N/L^2,\\
 D-P(F)&\le \big[600+80(1+\log K)(3.5+\log(K/L))\big]N/L^2 .
 \end{split}                                                            \tag{2}
$$

In particular $D=O(N\ell^2/L^2)$ unconditionally. The difference from $P(F)$ is $O(N\ell\log\ell/L^2)=o(N\ell^2/L^2)$. This is an additive estimate. A relative estimate would require information on $P(F)$ which we do not have. Neither $D=0$ nor $D>0$ follows. Even one missed pair matters in the original problem.

## Reserving sites

Write $Q=\operatorname{lcm}(1,\ldots,\lfloor\sqrt N\rfloor)$. Outside $X$, every site either divides $Q$ or is $pj$ for a unique prime $p>\sqrt N$ and $j<\sqrt N$. In the latter case $j\mid Q$. The first alternative is disjoint from every prime row under consideration. Make the following choices.

* Take [the reserve](reserve.md) $C$ of sites dividing $Q$, with mass $N^{-.12}\le w\le2N^{-.095}$. Its subset sums include every multiple of $1/Q$ between $w/3$ and $2w/3$.
* For every remaining prime $\sqrt N<p\le N/K$, take [the rectangular set](rows.md) $J_p$ of multiples $pj$ allowing arbitrary adjustment modulo $p$. They are all even and divisible by the same $\Delta\ge16\ell^2$. Write $J=\bigcup J_p$.

Both reserves are inside $(.5N,.9N]$. They are disjoint from each other, $X,Y$ and the ends. In the initial pattern select both reserves and every free neighbor of a site of $J$. Here a site is free when outside $X,Y$ and any fixed ends. Include any required selected ends, respect $Y$, and omit $X$ throughout. The sites in $C,J$ will later be available for deletion.

We use the following crude mass bounds,

$$
 |X|\le L^2 N^{.75},\qquad R(Y)\le1.05 h(1+\log K)/L<.012h,\qquad
 R(J)<.6/\Delta .                                                       \tag{3}
$$

For the first, for each $2\le a\le L/\log2$ sum $N/n^a$ over all integers $n>N^{1/(2a)}$, bounding by the first term and the integral from the cutoff. This costs at most $\sqrt N+N^{1/2+1/(2a)}/(a-1)$ per exponent.

For the second, for each $j\le K$ extend to all primes in $((m-1)/j,b/j]$. Throughout, the log of the argument is at least $L-6\ell-3>.988L$. Integrate [the Chebyshev function bound](rows.md#dimensions) against $1/x$ by parts and divide by the lower bound on $\log p$. This bounds $\sum 1/p$ in that interval by

$$
    \frac{h'+(2+h')/(2\cdot .988L)}{.988L}<1.05h/L,\qquad
              h'=\log(b/(m-1))<h+9/N.
$$

Sum with weight $1/j$. For the third, count all multiples of $\Delta$ between $.5N$ and $.9N$ with reciprocal weights. The result is at most $\log(1.8)/\Delta+2/N$.

## A path across mass one

There is a low starting set respecting the initial choices and meeting every adjacent pair except possibly pairs of forced or prescribed omissions. Start with a uniformly chosen parity, override it on $X,Y$ and fixed ends, fill free neighbors of forced and prescribed omissions, then include $C,J$ and the free neighbors of $J$. A prescribed selection costs extra mass at most $1/(2x)$ on average. A prescribed omission can require a change only if it was selected under the initial parity. Its removal and both neighbor fills cost on average at most

$$
                 \tfrac12(1/(x-1)+1/(x+1)-1/x)<.501/x .
$$

This bound is valid for adjacent prescribed omissions as a neighbor fill only counts free sites. Overcounting fills is harmless. Thus one of the two parities gives initial mass at most

$$
     (h+1/m)/2+.501(R(X)+R(Y))+2/m+w+3.01R(J)<1
$$

by (3), $h\le1.92$, and $m>.13N$.

From this set fill the remaining free sites, one at a time, until all are selected. At **each** step, including the start, correct each prime $\sqrt N<p\le N/K$ by deleting a subset of $J_p$ so that the selected cofactors have inverse sum zero modulo $p$. This exists by the rectangular construction. Fix the deletion by a deterministic rule depending only on the current uncorrected selection in that row, for example the first suitable subset in a fixed order. Corrections do not accumulate from one step to the next.

Every corrected mass lies on the $Q$-grid. In fact the contribution of a row with prime $p>\sqrt N$ multiplied by $Q$ is

$$
                      \frac1p\sum_{j:\ pj\ \rm retained} Q/j ,
$$

an integer by the row condition. All other retained sites divide $Q$. The first corrected mass is below one. The last is at least

$$
             h-R(X)-R(Y)-2/m-R(J)>1+w
$$

by (3) and $h\ge1.04$. Each individual step changes at most **one** prime correction. Its upward jump is at most

$$
           1/m+\max_p R(J_p)\le 8/N+2/\sqrt N<w/6
$$

since each row has at most $\sqrt N$ sites. The corrected masses need not be monotone.

At the first value at least $1+w/2$, the excess above one belongs to $[w/2,2w/3]$ on the grid. Delete a subset of $C$ of exactly that excess. This gives $R=1$ while keeping all the prescribed bits and the required ends.

## Counting missed pairs

Before any deletions only pairs of prescribed or forced omissions could be missed. These cost at most $d+2|X|$ and at most two more for separately omitted ends. Deleting from $J$ cannot create a missed pair within $J$ since all its sites are even. Every free neighbor is selected, so apart from pairs touching $X$ it suffices to count contacts between $J$ and $Y$. Deleting from $C$ at the end can cost at most $2|C|$ further pairs.

Here we use the full $2|X|$ allowance just once for all pairs touching $X$. By [the contact estimates](contacts.md), there are at most $560N/L^2+2N/L^3$ contacts between $J$ and $Y$. Since $2|X|+2|C|<N/L^2$, this proves (1). The remaining estimates in (2) follow from the same contact bound for $Y$ and $Y\setminus F$.

The row corrections and the final reserve are existence arguments. The proof supplies no practical enumeration at these sizes. All quantitative estimates on primes, the Fourier estimates and the assembly of these bounds remain subject to paper review.
