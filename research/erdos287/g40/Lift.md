# What survives the change to mass one

Assume the setup and [retained test](Core.md) and the paper inputs [G9](../notes/edge-mass.md), [the arbitrary-edge audit](../g23/abundanceaudit/README.md), [support](../g23/abundance/supports.md), [recovery](../g23/abundance/recovery.md) and [span](../g23/signs/span.md). Here we check the combination needed for this test, in particular the range above 1.92 and requested edges which may leave neighbouring fixed zeros. The lift begins on the grid through $N^{.501}$, so the earlier reductions starting on coarser arithmetic constraints are unnecessary.

Write $h=\log(N/m)$, $\rho(Z)=\sum_{n\in Z}1/n$. Let $F$ contain all sites in $I$ on ordinary rows $K_q<y$ such that no nonempty subset of the first $y$ cofactor inverses has zero sum modulo $q$. They are zero on every grid selection. The support and span estimates give

```math
\#\{\text{other sites of rows }K_q<y\}<N^{.11},\qquad
                 |\rho(F)-h\log y/L|\le100/L.
```

Use a successful retained test to get a grid selection. Thus the fixed endpoints and the requirements are consistent with $F$. Ignoring all arithmetic, the greatest mass with these constraints is achieved by filling every site outside $F$, giving at least $1+2000/L$ under (2) of [Core](Core.md). Indeed $h(1-\log y/L)$ is increasing in $h$, and $(\log y+2200)\log y/L<1$. Conversely $h\ge1+(\log y-102)/L$ is necessary for an exact selection, by $\rho(I)\le h+8/N$ and the same estimate.

For a low choice take the cheaper parity, add the endpoints, clear $F$ and fill neighbours of these zeros along required edges only. No required edge joins two members of $F$. The cost is at most

```math
(h+8/N)/2+16/N+16|F|/N<1-2000/L .
```

Indeed $h<1.974,\ |F|/N\le\rho(F)\le(2\log y+100)/L,\ \log y<1.1\ell$. This extends the elementary parity comparison used at $h\le1.92$.

Apply the G9 preparation and G23 second recovery to the grid selection as in the span proof. These supply a reference selection $U$, further fixed sites including the endpoints numbering below $82N/L$, and the union $G$ of prime pools and a last reserve of size below $.1N/L$. The fixed sites include $F$ separately, so the bound $82N/L$ charges only the others. Every fixed neighbour of $G$ is already one, and the fixed bits meet the requirements between them. The initial preparation keeps all short bits, and in this version the recovery fixes in particular the rows $K_q<100x$. The supplementary support lies within $(.387N,.95N]$, strictly interior here. Neither the preparation nor the pool sizes use a lower bound for the number of admissible backgrounds. The [audit](../g23/abundanceaudit/README.md#why-the-preparation-survives-arbitrary-omissions) checks the simultaneous pruning and neighbour constraints.

Restore these fixed bits on both low and high selections. Where a new zero would leave a required edge uncovered, fill the other end, which is free by consistency of the fixed bits. Impose ones on and next to $G$. This changes at most $246.3N/L$ sites per selection, hence less than $1971/L$ in mass. Join them through their union with single changes. Every intermediate selection still hits all required edges by inclusion. As in [the recovery congruences](../g23/abundance/recovery.md), use one fixed deletion answer per prime residue relative to $U$. These deletions cost below $.8/L$ and cannot create a new uncovered edge. The corrected masses are on the final grid, and one change before correction affects at most one prime answer. Each corrected step has magnitude below $w/6$, with $100/L^{11}\le w\le303/L^{11}$ the last reserve mass. Thus the sequence crosses $1+w/2$, and the excess at first crossing is on the final grid in $[w/3,2w/3]$. Delete precisely that amount from the reserve. These are interior sites with both neighbours one. This proves the claimed exact lift.

## Missing pairs and decision cost

Every exact selection restricts to masks whose missed retained pairs are a subset of its own misses. Conversely, given arbitrary masks satisfying (1) and endpoint choices, require all edges **except** those missed between retained sites. The extension and lift give an exact selection missing a subset of those misses. Both collections therefore have the same inclusion-minimal elements, including the case of empty collections. In particular one may minimize any increasing cost of the missed set, including its cardinality. This does not identify all nonminimal sets or all possible counts.

For existence with given required edges, first pin any rows with only the empty legal choice. An edge between two such rows is settled. A required edge from one such row to a remaining row becomes a unary demand on the latter. The remaining two-sided decisions number at most

```math
40\left(1+\log\frac{K_0}{.139y}\right)^2 \frac N{L^2}
       +2N/L^{10}+2N^{.11}<10^5 N/L^2.
```

The last two terms cover all incidences of exceptional sites and all nonforbidden rows below $y$. For the rest both ordinary rows have $y\le K_q<K_0<L^9$ and both cofactors are between $.139y$ and $K_0$. Use [the two-form bound and reciprocal sum](../g23/defect/contacts.md#two-elementary-bounds) with just the increasing sign. This estimate for the work does not require evaluating $y$ exactly. The algorithm can pin by local masks.

Choose a selected end per disputed required edge and consolidate all demands at each row. Each row now poses an independent residue problem. For an ordinary row one may just use addition of inverse residues on a bit array of length $q$, initializing at the forced sum. A power row may be enumerated in full, costing at most $2^{N/L^{10}}$ per row. Construction of the retained set uses only modular bit arrays, enumeration for $B_*$ on sets of size $O(\ell)$, and polynomial time in $N$ for site and row processing. Thus the existence decision costs $\exp(O(N/L^2))$ bit operations. For minimum cardinality of misses allow also a paid waiver of a disputed edge and minimize unary costs at each row. Any double payment on an edge hit anyway can be removed in an optimum. This preserves the bound for that cost. No such complexity claim is made for an arbitrary cost function given by an oracle.

This is an existence test. Constructing a corrected exact selection from a yes answer need not take the time of the decision. The exponent is still prohibitively large at either prescribed maximum.
