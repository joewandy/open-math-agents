# A direct packing proof for all three G35 windows

This proof replaces one finite cover in [G35](../../g35/Packing.md#reversed-count-on-a-whole-product). The three windows in the reversed estimate previously used 79,257 search nodes over 359 intervals. The new argument uses the odd cubic tests directly. It applies to arbitrarily many items, including equality at the boundary. It also supplies the premise for the [bin-14 rescaling](../Transfer.md). It leaves the other G35 calculations and the absolute cutoff unchanged.

## Statement

Let $p_1\ge p_2\ge\ldots\ge p_n\ge0$ be any finite list of real numbers satisfying

```math
\sum_{j<i}p_j+3p_i\le .560\quad\text{at every odd }i.
```

Let

```math
W\in[.036,.0835]\cup[.0985,.1765]\cup[.187,.241].
```

Partition the items among three bins with respective total lengths at most
$S=W,\ D=.255668,\ F=.3636-W$. The last two together must have total at most $G=.560-W$. Such a partition always exists.

The variables stand for logarithmic lengths of the long sieve primes. The extra short divisor and dyadic enlargement are paid separately. For the marked application the bin containing the designated factor was chosen **before** counting. Its choice and the signed table are not part of this lemma.

## Reduce to a short prefix

If every item doubled plus its predecessors is at most the sum of two capacities, put the next item in either bin that fits. If both failed, the remaining total would be less than twice the item. The given list obeys this test at .560, by monotonicity and the preceding odd test at even positions.

At all times the residual capacities satisfy $D+F-G=H=.059268$. Plan for just the three individual capacities on a prefix. Follow the plan in the original order until $D\ge G$ or $F\ge G$. At that point use only $S,G$, putting everything in the second of these into a single bin that covers $G$. The doubled test still holds on the remaining list. Before this switch the individual capacities $D,F$ are both below $G$, so each planned move respects the joint budget too. Both are also above $H$. A remaining tail with all items at most $H$ can therefore be finished in the same fashion. This is [guide](../../g35/lean/G35Pack.lean).

Use decreasing letters $a,b,c,d,e,f,g,h$ for the first eight items, padding a shorter prefix by zeros. We will plan four, six or eight items. The ninth, if present, is at most $.560/11<H$. In the cases below the two bins outside the middle have total capacity $S+F=.3636$.

### Four items when the fifth is absent or at most H

Put $b,c$ in the middle. Indeed $3a\le.560,\ a+b+3c\le.560$, so $c\le.112,\ b+c\le(.560+b)/3<.249$.

* If $d>.0985$, then $a+4c\le.560$ gives $a<.166$. The outside pair $a,d$ passes the doubled test because $a+2d\le(.560+a)/2<.3636$ and $2a<.3636$.
* Otherwise, in the first window $a+d\le a+c\le .140+3a/4\le.280$, so both fit in $F$. In the second window put $a$ in $F$ and $d$ in $S$. In the third put $a$ in $S$ and $d$ in $F$.

This last split extends the original third-window observation to the other two ranges.

### Six items when e exceeds H and the seventh is absent or at most H

If $a\le.1672$, put the smaller of $a+d+e$ and $b+c+e$ in the middle. Their sum is at most $.560-e<2D$. The outside triple is $b,c,f$ or $a,d,f$. The three doubled tests are bounded by $2a,\ a+2c,\ a+c+2e$. These fit by $a+4c\le.560,\ a+2c+4e\le.560$.

If $a>.1672$, put $a,f$ in the middle, which fits since $a+6e\le.560$. For $b,c,d,e$ outside, use

```math
2b\le.560-5H,\quad b+2c\le.336,\quad
 b+c+2d\le b+c+d+2e\le.560-a-e<.3636.
```

Here $d\le.112<2e$ and $2b+3c\le.560$.

### Eight items when g exceeds H

Put $e,f,g,h$ in the middle, padding $h=0$ if absent. Their sum is at most half the total. By the seventh test the total is at most $.560-2g+h\le.560-H$, so they fit. The remaining four have sum at most $.560-5H$ and largest entry at most $.560-8H$. Adding those bounds gives less than .3636, enough for every doubled test. This proves the statement.

## Attribution and checks

The independent reader of the amended primary packet supplied the third-window argument for the bin-14 application. I extended it to all three intervals, used zero padding for the sixth and eighth entries and formalized the result. [WindowSteps](WindowSteps.lean) proves the individual placements. [Windows](Windows.lean) verifies the extraction of the prefix, tail rule and full conclusion for every finite list under the stated inequalities. The recursive predicate Cubic consumes items two at a time. It passes the second item as the next upper bound and deducts both lengths. Its initial upper bound .560 follows from the first cubic test.
