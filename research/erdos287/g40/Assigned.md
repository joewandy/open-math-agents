# The test at the two prescribed maxima

> This account describes the situation at G40. The [G41 comparison](../g41/compare/README.md) subsequently settled the sign at $a=8200$ on its analytic inputs. The $a=434$ case remains open here.

Take $N=42\cdot30^{2^{2^a}}$ for $a=434$ or $8200$, $L=\log N$, $\ell=\log L$. Work first at the **actual** start $m=9N/25$. It is an integer, and both endpoints divide the least common multiple through $\sqrt N$. Indeed for $r=2^{2^a}$ the prime powers in $N$ are at most $2^{r+1},3^{r+1},5^r,7$, respectively. Replacing the cap by the specified start changes the two largest odd factors to $3^{r+3},5^{r-2}$, both still below $\sqrt N$. Since $\log(25/9)>1.02$, the margin in [Core](Core.md) holds. This window is strictly shorter than those in [the explicit G23 ordered criterion](../g23/ordered/short.md), which needs $\log(N/m)\ge1.04$. That criterion has a stronger exceptional bound at its own primary cutoff and preserves more specified bits. The asymptotic [earlier sparse criterion](../notes/sparse.md) has no asserted numerical onset. The new graph step uses the restricted ratio of the uncertain multipliers already at these assignments.

## Which gaps might need to depend on the list?

The endpoints belong to no retained row. Empty masks on all rows are allowed if no edges are required, so the lift already gives exact lists at these **two fixed endpoints**. This recovers an instance of [G28](../g28/Optimal.md). For each retained site $n$ mark it dead if there is no single mask of its own row satisfying (1) in Core and selecting $n$. A pair in the span is missed by **every** exact list with these endpoints if and only if both sites are dead.

Indeed two dead sites are omitted by restriction. Any other edge either touches a nonretained site, or can be hit by one mask and empty choices elsewhere. Require just that edge in [the lift](Lift.md). This gives an exact list hitting it. This argument is about an edge. It does not claim that every individual prescribed bit survives correction.

If two consecutive dead sites exist the gap follows at this start. Otherwise place a demand at the live end of each edge with a dead end. For an edge with two retained live ends introduce a Boolean variable specifying which end to use. For each row and each inclusion-minimal set of its incoming demands that no legal mask can meet simultaneously, forbid the conjunction of those demands. This includes a contradiction from unary demands alone. Demanding the same site twice costs just one site. Such a formula is satisfiable if and only if there is a covering list of mass one. In one direction orient using an actual list. In the other, a compliant orientation admits a full legal mask on each row since a failed demand set contains a minimal failed set. Now use the extension and exact lift. Higher-order failures cannot in general be replaced by checking all pairs of demands, as the small controls illustrate in their own domains.

Consequently at these endpoints there are three mutually exclusive possibilities.

1. Two consecutive dead sites give a gap common to all lists.
2. There is no such pair and the formula is inconsistent. Every list has a gap, and for every proposed gap position some exact list hits it.
3. A consistent choice constructs a counterexample by the paper lift.

Nothing here shows which case holds. The distinction can be made without enumerating the original exact lists. The inter-component calculation of [Separate](Separate.md) is one way to decide the formula, with a bound still far beyond computation.

## What if the start is allowed to vary?

At either assigned cap the same empty-mask test and conclusions apply to every start in the range of Core and its mass margin that divides $P$. At another start require its endpoint mask first. If none is possible, no list exists there. Otherwise use the same argument with each local mask catalogue restricted by any endpoint on that row, picking arbitrary allowed masks elsewhere instead of empty masks. There is no need to choose the same missed pair at different starts.

The harmonic bound puts any actual start below $.37N$. The paper inputs of [G36](../g36/Theorem.md) cover starts through $.139N$, and those of [G39](../g39/Theorem.md) cover starts through $.332N$ at the larger cap. For a start failing the margin of Core, even a yes on the grid does not certify the exact sum. By [Lift](Lift.md) the only undecided part of the mass comparison has

```math
1+(\log y-102)/L\le \log(N/m)<1+(\log y+2200)/L .
```

The [sparse test](Sparse.md) covers this strip with its own additional conditions. It also works on the rest of the stated domain and can be used without any test of the transcendental boundaries. Thus one has an exact decision procedure over all starts subject to the stated paper inputs. No outcome of that procedure at an assigned cap has been computed.

The conclusion about one start has different consequences in the two directions. A cover there would already disprove the conjecture. A rejection there would leave the other starts to check. Neither the number of graph edges nor a shortage of simultaneous **common** gaps determines the answer.
