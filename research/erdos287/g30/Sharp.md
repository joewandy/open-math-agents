# How much can a guarantee of one good distance force?

The [coarse grid](Spacing.md) gives a collection fixed per cell and [near-minimal cost](Windows.md). Here we drop the requirement of a preassigned grid. This gives a substantially smaller bound on the exceptional length. The saving uses the fact that **any two successive advances together are large**, even when the first one barely advances at all.

## A smaller exceptional set on the same arithmetic input

Use [Count, (1)](Count.md), including its additional preprint estimates. Keep $U,L,\ell,W,D,T,Q$ from there. Call a group of $Q$ pairs compact if all its primes and sites are distinct, $z_{\max}\le 1.001 z_{\min}$ for its left sites, and every pair has the arithmetic bounds of Count with some $K$ (allowed to vary). Its coverage interval is

```math
z_{\max}+1\le M\le\lfloor e z_{\min}\rfloor .
```

These are prime certificates as in [Cost](Cost.md). At each integer in the interval the **entire group** is missed by every exact list. With arbitrary subsets of spans of full mass at least one, every pair hit charges a different failed prime test.

Within $[U/D,U]$ set

```math
c=e(1-10/T),\quad t_M=(1+5/T)U/M,\quad J_M=[t_M,ct_M].
```

For any integer $M$ lacking such a group, the interval $J_M$ is forbidden to the output distance in Count. Indeed

```math
(1+5/T)/(1-2/T)<1.001,\qquad c(1+5/T)<e(1-2/T).
```

Thus if the union $F$ of these forbidden intervals contained all positive distances of 63 points, the one successful distance would supply a compact group covering a supposedly deficient maximum. All distances concerned lie in $[1,64D]$.

Here is the component estimate from [G22](../g22/windows/README.md#4-control-whole-intervals-of-failures) with the constant exposed. Sort the components $[a_i,b_i]$ of $F$. Put $r_i=b_i/a_i\ge c$, where $2.7<c<3$. For the first component fit $\lfloor r_1\rfloor+1>r_1$ equally spaced points in $[0,b_1]$ with step $a_1$. For each next component $[a,b]$ the old points are in $[0,a]$.

* If $r=b/a\le3$, translate the more populated half of $[0,a]$ into $[2a,2.5a]$ and add the copy. The new cross distances lie in $[a,b]$, and the number grows by at least 1.5.
* Otherwise use copies at offsets $0,2a,\ldots,2ja$, where $j=\lfloor(r-1)/2\rfloor$. Cross distances are in $[a,b]$, with growth by $j+1\ge2$ and $r<2j+3\le2.5(j+1)$.

In either case growth is also at least $r/2.5$. Since 63 points are impossible, there are at most eight components and $\prod_i(r_i/c)<62/c$. Each $J_M$ is contained in one component. Undoing the change of coordinates covers the deficient integers by at most eight disjoint intervals

```math
[\,c(1+5/T)U/b_i,\ (1+5/T)U/a_i\,].
```

The ends are themselves deficient integers, since the union was finite. The total log length removed is strictly less than

```math
\log(62/e)+11/T < 3.128 .                       \tag{1}
```

This includes the case of no deficient integers. The product bound follows also in that case by the empty product convention.

For ordinary length, shifting all these intervals upwards until they touch one another and the top, preserving their ratios, can only increase their lengths. Thus more than $(c/62)U-U/D-9$ integers remain. Even after discarding maxima without a list starting at least at $M/3$ by [the G28 estimate used in Spacing](Spacing.md#counting-maxima-as-integers), **more than $.04384U$** remain. Here use the actual bound $1.01\cdot1.02\cdot6\ell U/L<10^{-6}U$, and $c>2.71828$. Every such integer is attainable, and every exact list ending there misses at least $\lfloor U/L^{1100}\rfloor$ disjoint adjacent pairs. No density in an arbitrary short interval is asserted.

## A collection with bounded extra cost

Use the surviving runs just obtained. Write $\mu$ for their log length. With the meanings and hypotheses of [Windows](Windows.md), for every $1\le m\le\lfloor U/L^{1101}\rfloor$,

```math
m(\mu-10)\le\tau_m\le\kappa_m\le m(\mu+54).             \tag{2}
```

The lower bound uses the same extra G28 reserve input as in Windows. The error is independent of the number of scales in the window.

Run the same greedy algorithm, this time maximizing the end of a **compact** group. Order all starting points across the runs increasingly. If $y'$ follows $y$, then $y'\ge F(y)$, even between runs. In the latter case the end cannot reach the first removed integer, which is deficient. The new group's right end is larger. It cannot cover $y$, so its largest left site is at least $y$. By compactness

```math
F(y')> e\,y/1.001 > 2.715566 y .
```

In particular each of the two subsequences of alternating starts grows by a ratio exceeding $r=2.715566$. The step count is at most $2(1+W/\log r)$, which easily allows the same global pruning of primes and sites as in Windows.

The loss proof there still applies because every output group in Count is compact. For each $40/T\le h\le1$ the five groups of starts with loss at least $h$ now contain at most $10(1+\log(2+8/h)/\log r)$ starts in total, by the two alternating subsequences. Integration gives total loss below

```math
80(1+W/.999)/T+10(1+(1+\log10)/.999)<45.
```

At most nine overshoots give the plus 54. For the lower bound pack exact lists as before, choosing strictly fewer than the run length divided by $1+1/W$ intervals if its right end is excluded. Rounding still costs at most one per run. This proves (2).

## A sharp limit on what the geometry alone says

Take the idealized distance statement. A set of available positive real distances meets the positive differences of every allowed 63-point set. A distance $d$ serves a cap $M$ if $U/M\le d\le eU/M$. This model has no rounding costs and may supply unlimited copies of every available distance.

Even in this ideal model, the supremum of the possible log length of **one completely unserved interval** is

```math
\log(62/e).
```

Indeed the demands from $[B_1,B_2]\subseteq[U/D,U]$ fill $[U/B_2,eU/B_1]$. If the ratio of these ends reaches 62, then the 63 points with step $U/B_2$ have all their positive differences there. Conversely, for any $1<b<62/e$, allow every distance outside $[1,eb]$. Any 63 distinct points of minimum spacing at least one have span at least 62, so the condition holds. The whole range $[U/b,U]$ is unserved. The same construction works at an interior location by scaling the forbidden band, since any set with all distances in $[a,eba]$ would have span at least $62a$.

Even demanding the ideal property at **every** scale leaves room for infinitely many such holes with a fixed set of real positions. Exclude from the available positions $z$ the bands $[M_j/(eb),M_j]$, with $M_j=\exp(2^j)$ and $j$ sufficiently large. A test at $U$ can only use $z=U/d\in[U/(64D),U]$. This range intersects at most one deleted band since two would require $\log U\ge 2^{j+1}-\log(eb)$ and $\log U-\log(64D)\le2^j$ simultaneously, impossible for large $j$. One band removes a distance interval of ratio at most $eb<62$, still permitting the 63-point condition. Yet no cap in $[M_j/b,M_j]$ has an available position in $[M/e,M]$.

The examples are countermodels to a **geometric inference**. They contain no prime data and imply no actual failures of the arithmetic test. They show why further increasing the number of pairs returned on a single unspecified edge cannot by itself settle every maximum. A proof must constrain *which* separations succeed, exploit further arithmetic, or force a contradiction in the full selection without relying on such a pair.
