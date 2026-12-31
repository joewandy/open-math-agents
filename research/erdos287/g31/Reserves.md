# Two disjoint ways to repair all lower digits

**A separate paper result.** We improve the number of positions sufficient for the [G23 simultaneous lower-digit repair](../g23/universal/README.md#when-no-missed-pairs-are-permitted). The order of growth improves when labels repeat often. The new proof also supplies two disjoint sets of available positions, each of which can serve every sequence of residue requests. Only one of the two sets is used in a given correction. This is a statement about repairing a common assignment. It does not provide the assignment.

## Coloured paths and residue costs

Consider finitely many disjoint lists of available positions on a line. In list $i$ attach a nonzero label modulo an odd prime $p_i$ to each position. We require all positions chosen across all lists to be mutually nonadjacent. A reserve is an independent set of positions such that the subset sums of its labels **in each list** separately give the whole corresponding prime field. It can answer targets learned in any order, including targets depending on earlier choices. A zero target can be served by the empty set.

For a single list write $n$ for its size, $p$ for its prime, and $u\ge1$ for an upper bound on the multiplicity of any individual residue. Group a residue with its negative. Write $\lambda_j$ for the combined multiplicities, in nonincreasing order. We use [Balandraud, Theorem 6, equation (5)](https://arxiv.org/pdf/0907.3492v1#page=12), which bounds the number of distinct subset sums, including zero, below by

```math
\min\left(p,1+\sum_{j\ge1}j\lambda_j\right).
```

If the combined multiplicity is at most $v$ and the size is $s=vd+r,\ 0\le r<v$, this gives a lower bound of $\min(p,1+A_v(s))$, where

```math
A_v(s)=v\,d(d+1)/2+(d+1)r\ \ge\ s^2/(2v)+s/2 .
```

Indeed moving copies to earlier groups minimizes the weighted sum. The difference in the displayed inequality is $r(v-r)/(2v)$. Write $b_v(p)$ for the least $s$ with $A_v(s)\ge p-1$. In particular $b_v(p)\le\min(p-1,\lceil\sqrt{2v(p-1)}\rceil)$.

**Simultaneous theorem.** Choose an integer $u\le v\le2u$ independently on each list. Make a colour of each opposite pair whose combined count **exceeds** $v$. Make one further colour of the remaining positions of that list, omitting empty colours. No colour is shared between lists. If the sizes $c$ of these colours on each list satisfy

```math
\sum_c\left\lfloor(c-1)/2\right\rfloor\ \ge b_v(p),   \tag{13}
```

where each colour is counted once, two disjoint reserves exist.

To prove this, order **all** positions at once and join successive ones, even across gaps. Any actual adjacency is an edge of this path. By [Alishahi and Meunier, Theorem 1](https://arxiv.org/pdf/1704.02921v2#page=1), there are two disjoint independent sets leaving exactly one position of each colour out, with the sizes in that colour differing by at most one. Each therefore retains at least $\lfloor(c-1)/2\rfloor$ positions of that colour. In an individual heavy colour each retains at most $\lfloor c/2\rfloor\le u\le v$, since $c\le2u$. In the remaining colour each opposite pair had count at most $v$ already. Apply the preceding bound in each list of each set. This proves (13).

In particular the following tests suffice, with no knowledge of the labels beyond $u$.

* Taking $v=2u$, it is enough that $n\ge 2b_{2u}(p)+1$. In particular $n\ge2\lceil2\sqrt{u(p-1)}\rceil+1$ works.
* Taking $v=u$, there are at most $n/(u+1)$ heavy colours. Each colour costs at most one relative to half its size. Thus it suffices that

```math
n/2-n/(u+1)-1\ge b_u(p).                          \tag{14}
```

  When $u\to\infty,\ u=o(p)$, the sufficient size has leading constant $2\sqrt{2}$ in units of $\sqrt{pu}$. This follows by solving (14) with $b_u(p)\le\lceil\sqrt{2u(p-1)}\rceil$. For a fixed small $u$ the first test can be better.

There is extra freedom. With slack $r_i$ in (13) for list $i$, any $r_i$ positions in one reserve on that list can be assigned arbitrarily as deleted or kept before answering the target. Even after removing these positions, the remaining labels have the required size and multiplicity bound. Subtract the contribution of the mandatory deletions before solving. Thus one reserve allows simultaneous arbitrary decisions on $\sum_i r_i$ indicated bits.

## The arithmetic transfer

Use exactly the notation of [G23](../g23/universal/README.md) here, independent of [the precision theorem](Precision.md). Let $\log N\ge10^{18},\ .99N\le b\le N,\ 1.04\le\log(b/m)\le1.92$. A word on $[m,b]$ selects both ends and meets every adjacent pair. Put $C=\operatorname{lcm}(1,\ldots,N)$ and use the cubic multiplier $D$, with $a_p=v_p(C)$ and $E_p=v_p(D)$. A base is active when $E_p<a_p$. For $p\ge10^9$ active require $p\mid CR$, where $R$ is the selected reciprocal sum. On smaller active bases require the full $p^{a_p-E_p}\mid CR$.

Suppose such a word exists. Fill every divisor of $D$ in the interval and every site at an exact level $q=p^f,\ p\ge10^9,\ E_p<f<a_p$. Use one list per such level. Let $K=N/q\ge p$. Available positions may be **any subset** of the interior sites $qj$ of exact valuation $f$ whose two neighbours are selected after the filling. Label them $j^{-1}\bmod p$. Each residue has multiplicity at most

```math
u=1+\left\lfloor (b-m)/(qp)\right\rfloor\le1+K/p.
```

In particular, the first test above is met if each list has at least

```math
2\lceil2\sqrt{2K}\rceil+1                         \tag{15}
```

available positions, since $u\le2K/p$.

Whenever (13) holds on each list, we obtain a covering word with $DR$ integral. Indeed $q>N^{.667}$, so the lists are disjoint, each $j\le N^{.333}$ divides $D$, and $p\nmid j$. Start with the multiplier $F$ of exponents $a_p-1$ at the relaxed active bases and $E_p$ elsewhere. The assumed tests mean exactly that $FR$ is integral. All the fills divide $F$. Use one reserve and process levels in descending order at each base. On reaching $p^f$, the current $v_p(F)=f$. Deleting $qj$ subtracts the integer $F/(qj)$ from $FR$, of residue $(F/q)j^{-1}$ modulo $p$, with a common unit $F/q$. Realize the **current** numerator modulo $p$, delete that subset, then divide $F$ by $p$. This argument uses the updated mass including all carries. At the end $F=D$. Neighbours of the chosen deletions were selected before any deletion and no two deletions touch. No endpoint is deleted.

On the separate G23 exact mass implication and preservation of high bits, each such choice gives an actual unit sum covering every pair with the same short pattern and retaining the corrected bits of all multiple-digit rows. The latter transfer is a prior paper input. When the prescribed slack positions are distinct, their $2^{\sum_i r_i}$ patterns therefore give at least that many distinct exact words under this hypothesis. Even without slack the two correction attempts use disjoint deletions at the relaxed levels. They might both use none.

For a fixed input that cannot be lifted preserving the specified high and short choices outside these levels, some level has fewer free sites than (15) **if the requested preservation is guaranteed by the cited return**. For example take the same short and highest-power high bits. With all available sites allowed, at least

```math
(b-m)/q-K/p-3-\left(2\lceil2\sqrt{2K}\rceil+1\right)
```

different exterior omitted neighbours then block the level, on different active bases. Indeed remove endpoints and sites with $p\mid j$, and charge one omitted neighbour per blocked site. A common other active power above $N^{.667}$ for two of them would divide a nonzero signed difference of the two indices of size at most $2K$, impossible. A neighbour cannot be on the same base. The count uses one common filled word. No positive density of feasible one-digit inputs is asserted.

## Why the gain and its limit are genuine

The earlier simultaneous condition in [G23](../g23/universal/README.md#when-no-missed-pairs-are-permitted) was $4(2\sqrt p+3)(1+K/p)$. It used two halvings followed by a count of distinct residues. Better path splitting alone still leaves the factor $1+K/p$ when one discards repetitions. Keeping multiplicities with the old quarter-size path selection gives the square-root order in (15), with a worse constant and only a single guaranteed reserve. The growth-order gain comes from the additive bound. The new sharp two-reserve statement uses the interaction with the path colours. If one merely tests each list for completeness before accounting for adjacency, two neighbouring singleton lists over the field of two elements already illustrate the logical problem. An odd-prime example uses the four positions with colours $A,B,A,B$, each label one modulo 3. Each list alone is complete, but target two in each list needs all positions.

For a sharp comparison of **two disjoint universal reserves**, put $N=c p^6,\ c=\lfloor\log p\rfloor,\ b=N,\ m=\lfloor N/3\rfloor$, with $p$ prime tending to infinity. Then $a_p=6$ and $E_p=4$. Indeed $4<.667\log_p N<5$ eventually, exponent five is ineligible and the length $c$ at six is below the cubic threshold of order $\log^4 p$. Thus the fifth level is relaxed, $K=cp$, and the multiplicity upper bound is $(2/3+o(1))c$. The old sufficient count has order $c\sqrt p$, whereas (15) has order $\sqrt{cp}$. The ratio is unbounded.

These are actual cofactor positions. In the interior cofactor interval choose $u'$ complete consecutive blocks of $p$ integers, with $u'=(2/3+o(1))c$. Each nonzero inverse residue occurs once per block. Offer only the positions with signed labels $\pm1,\ldots,\pm t$ in these blocks, where $t$ is the largest integer with $u't(t+1)<2(p-1)$. There are $(2\sqrt2+o(1))\sqrt{pu'}$ such positions. Their total absolute weight with these signed representatives is below $2(p-1)$. Every complete subset-sum reserve must have absolute weight at least $p-1$, since the width between its least and greatest integer subset sums is the sum of the absolute weights and the interval must contain at least $p$ integers. Two disjoint complete reserves are impossible. This matches (14) to first order for the worst allowable availability subsets in this family. With $p-1$ in place of $2(p-1)$ it gives the corresponding obstruction of order $2\sqrt{pu'}$ to one complete list before imposing joint adjacency.

The example restricts which sites are offered. It makes no claim that the excluded sites are all blocked by a realizable global pattern, or that a particular digit arising in an actual word cannot be repaired by other means. The finite checks verify 63,417 bounded-multiplicity vectors and 29,523 coloured paths. They are tests of the two separate ingredients. The asymptotic comparison is the argument above.
