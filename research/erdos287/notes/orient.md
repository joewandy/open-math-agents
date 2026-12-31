# G8 · Orienting arithmetic contacts

**A tractable case.** First force every contact with only one possible end,
updating the row choices each time. Remove leaves. In each connected component
let $k$ be the number of remaining contacts minus the number of remaining
rows. Then **demands of size at most $k+1$ suffice**. For $k=1$ this
gives 2-SAT even with arbitrarily long chains. There is an exact algorithm
using at most $2^{k+1}$ tree passes per component.

**Where the simpler tests fail.** Two even cycles can conflict despite
passing every weighted capacity test. With $k=2$, a real arithmetic
example needs a triple. Its full list of 32 selected contacts is minimal
under deletion. All examples below use actual primes, sites and consecutive
pairs. The last three use selected subfamilies of contacts. These results
concern the row constraints in G8 and leave the complexity
of unrestricted arithmetic instances open.

## Which choices are independent?

Use the interval and top powers of the row test.
A row $v$ has sites $Pj$, $m\le Pj\le M$, where $P=p^a\le M<pP$.
A legal word selects cofactors $C$ with
$\sum_{j\in C}j^{-1}=0\bmod p$. Include any compulsory sites when
forming the catalogue. Reject if a row has no word. All examples use
$P=p>\sqrt M$, with neither $m$ nor $M$ in the retained rows.

Each contact $x,x+1$ gives one edge between the rows of the two sites.
An orientation points to the row responsible for serving that contact.
At $v$ a set of incoming edges is admissible when **one** legal word
selects all their sites, possibly more. Call this downward-closed family
$D_v$. The orientation formulation is exact for the specified contacts.
Pick one serving endpoint of each covered pair in one direction. In the
other direction choose a witnessing word independently at each row. Separate
incidences can demand the same site, which is selected only once. For
example, contacts 76 and 77 at prime 11 both ask for cofactor 7.

This reduction retains no global mass equation. Infeasibility excludes
an exact list with the given span. Feasibility alone makes no claim about
such a list.

## Why the number of extra contacts matters

If an edge can be served only at one end, require it there, filter that
row's words and remove the edge. Repeat until every remaining edge is
individually possible at both ends, or some edge has no end. A leaf can
then take its incident edge and disappear. Discard isolated vertices as
well. All further size bounds count only **new** demands beyond those
already forced.

In a nonempty connected component of the remaining graph, put
$k=|E|-|V|\ge0$. Relax each row by checking every subset of its
incoming edges of size at most $k+1$. Any orientation satisfying these
checks can be changed into a genuine solution.

* Start at a vertex of indegree zero and follow outgoing edges up to the
  first vertex of indegree at least two. Every internal vertex of indegree
  one has an outgoing edge since the minimum degree is two. A first
  revisit would already supply a second incoming edge, so a stopping
  vertex exists.
* Reverse this path. The start gains a singleton, internal vertices swap
  one singleton for another, and the end loses a demand. All relaxed
  checks still hold and the number of zero indegrees drops by one.
* With no zero indegrees, $\sum_v(\deg^-(v)-1)=k$ is a sum of
  nonnegative integers. No row now has more than $k+1$ incoming edges.
  Its whole demand passed a check.

This proof also works with parallel edges. For $k=0$ orient the cycle
consistently. For $k=1$, one Boolean variable per edge and a clause
forbidding each impossible pair give an exact 2-SAT instance. In general
$\sum_v(\deg(v)-2)=2k$, so at most $2k$ vertices have degree above
two. Long chains and high simultaneous demand are different issues.

**Algorithm.** Take a spanning tree and try the two orientations of each
of the $k+1$ edges outside it. Require the guessed demands. Process
tree leaves toward the root, giving the leaf its remaining edge if that
extends its current demands. Otherwise the parent must take it. This is
exact because assigning an edge to a willing leaf only relaxes the
parent's requirements. Components cost a sum of running times, with
$O(2^{k+1}(|E|+|V|))$ row queries per component after preprocessing.
Singleton viability also resolves connected trees and unicyclic components
directly by pointing tree edges away from a root or cycle.

The query cost matters. Subtract the forced inverse residues once per
distinct site and run modular subset sum on the optional sites, starting
from residue zero. This takes $O(p\,|J|)$ elementary bit operations for
the residue table, given the inverses, and $O(p)$ bits of workspace.
Thus the algorithm is fixed-parameter tractable in $k$ with a membership
oracle or an explicit word table. For succinct arithmetic input the direct
query bound is pseudopolynomial in $p$. We have no uniform bound on $k$
for those inputs.

## Exchange and counting tests

For $F\subseteq E$, write $r_v(F)=\max_{S\in D_v}|S\cap F|$.
A necessary condition is

```math
|F|\le\sum_v r_v(F)\qquad(F\subseteq E).       \tag{1}
```

If every **incidence** family $D_v$ is a matroid, (1) is sufficient by
[the matroid union theorem, Theorem 1](https://theory.stanford.edu/~jvondrak/MATH233B-2017/lec13.pdf#page=1).
Union rank $|E|$ means the contacts are covered by independent sets,
one per row. Downward closure removes overlaps. The hypothesis must
account for repeated sites. Two incidences for one site and one for
an incompatible site already have maximal demands of different sizes.

Allowing delta-matroids does not enlarge this downward-closed class.
Symmetric exchange requires that for $A,B$ in the family and
$i\in A\triangle B$, some $j\in A\triangle B$, possibly $i$
itself, has $A\triangle\{i,j\}$ in the family. Suppose $|A|<|B|$.
Starting at $B$, insert each missing element of $A$ by symmetric
exchange against $A$. Each step drops at most one element outside
$A$, and size never decreases. The resulting set contains $A$
and some element of $B\setminus A$, giving matroid augmentation by
downward closure. Conversely, deleting a member is always possible.
To insert $i\in B\setminus A$, start at $(A\cap B)\cup\{i\}$
and augment from $A$ until size at least $|A|$. This inserts
$i$ and drops at most one member of $A\setminus B$.

A downward family is closed under coordinatewise majority precisely
when every minimal forbidden set has size at most two. A majority
containing a forbidden singleton or pair forces one of the three inputs
to contain it. For a larger minimal forbidden set, three distinct
single deletions have the forbidden set as majority.

**An actual failure of all three local properties.** In $[16,103]$
retain prime rows $11,13,17,19$. The six induced contacts start at
$33,38,51,65,76,77$. All their ends work individually. At prime 13
the legal cofactor words and their projections onto the four contact
sites $3,4,5,6$ are as follows. Each digit denotes a cofactor.

| Family | Members or maximal members |
| --- | --- |
| Exact words | $\varnothing,67,234,256,2357,23467$ |
| Exact contact projections | $\varnothing,6,34,56,35,346$ |
| Maximal contact demands | $35,56,346$ |

On both all-site demands and contact demands, $35$ cannot be augmented
from $346$. Symmetric exchange fails from $346$ toward $5$ when
inserting 5. The majority of $35,56,36$ is the impossible $356$.
These failures occur even with distinct sites at the offending row.
The exact words also fail symmetric exchange, from the empty set toward
$234$ at 2. For exact projections use $346$ toward $35$ at 5.
The majority of $2357,256,23467$ is the illegal $23567$, and
projecting the same example gives the illegal $356$. The six-contact
problem itself is feasible. Failure of a local closure property alone
gives no complexity lower bound.

### Two ranges where counting suffices

On a forest, (1) is exact for every choice of downward families.
An inclusion-minimal infeasible set $F$ is connected. No incident
vertex can serve all its edges of $F$ at once, since otherwise one
could solve the proper remaining subset and override that vertex.
Writing $V(F)$ for the incident vertices gives
$\sum_v r_v(F)\le 2|F|-|V(F)|<|F|$ on a tree.

The weighted version of (1) requires, for every nonnegative $w$,

```math
\sum_{e\in E} w_e \le
        \sum_v \max_{S\in D_v} \sum_{e\in S}w_e .               \tag{2}
```

This is exact on pseudoforests, where each component has at most one
cycle. Indeed (2) survives a forced assignment. Give the forced edge
weight larger than the sum of all other weights. Its only possible
row must take it in any maximizing choice at that row. Cancel its
weight to obtain (2) on the filtered problem for arbitrary remaining
weights. An edge impossible at both ends would violate (2) by itself.
After forcing, the tree and cycle orientations above finish the proof.

## Where counting and pair checks separate

### All six induced contacts pass (1), yet conflict

In $[50,172]$ retain $17,19,23,47,59$. The induced starts are
$68,94,114,118,152,170$. The last three primes allow only the empty
word. The first four starts force $4,7$ at 17 and $5,6$ at 19.
Row 19 then cannot take either 8 or 9. Row 17 would have to add both
9 and 10. It can add either alone, never both. The original full ranks
are $3,3,0,0,0$. Every one of the 64 subsets passes (1), and all
63 proper subsets are feasible. Filtering forced choices detects the
conflict immediately.

### Even cycles passing every weighted test

In $[218,593]$, 23 of 38 induced contacts leave eight edges after 15
one-sided demands. Each entry is a contact start. A maximal option is a
set one legal word can serve in addition to the forces.

| Prime | Forced starts | Maximal options after forcing |
| --- | --- | --- |
| 29 | 232, 261, 290, 463 | 406 or 434 |
| 31 | 278, 310, 403 | 434 or 558 |
| 37 | 222, 481, 555 | $\{258,406\}$ or $\{369,370\}$ |
| 41 | 451, 533 | 328 or 369 |
| 43 | 301, 430 | 258 or 558 |
| 47 | none | 328 or 423 |
| 53 | 317 | 370 or 423 |

The cycles on rows are $37,43,31,29,37$ and $37,41,47,53,37$.
Each needs at least one edge served by 37, since the three other rows
can cover only three edges. But 37 can serve ends of only one cycle
at a time. Its first option uses cofactors $7,11$, the second uses
cofactor 10 once for the two demands at site 370.

To prove (2) for **all** weights, choose each of the two options
with probability $1/2$ at each row. Every flexible edge has half
coverage at each end. Every forced edge is always served. Summing
expected scores, bounded by the maxima, proves (2) both before and
after forcing. A 2-SAT test catches the conflict since $k=1$.
Every single deletion of a selected contact restores feasibility.
This rules out criteria requiring an odd cycle in the residual **row
graph**. Implication graphs built from signed clauses are different.

The same phenomenon occurs with four distinct sites at the central row.
In $[216,588]$, 25 of 48 induced contacts leave the cycles
$29,53,37,43,31,29$ and $29,47,41,29$ after 17 forced contacts.
Row 29, already requiring cofactors $8,9,10,15,20$, can add
$\{11,16\}$ or $\{13,17\}$, with no cross pair. Again every
single deletion works and the two half choices prove (2).

### A triple is necessary at excess two

Take $[347,945]$, using 32 of 53 contacts. After 22 one-sided
forces the seven peripheral rows form the cycle

```math
59 \xrightarrow{530} 53 \xrightarrow{583} 73
 \xrightarrow{803} 67 \xrightarrow{737} 41 \xrightarrow{369} 37
 \xrightarrow{851} 71 \xrightarrow{354} 59 .
```

The labels are contact starts. Three spokes join 43 to 59, 73 and
41 at starts $472,730,860$. Every peripheral row can serve any
one of its remaining edges, never two. At 43 the forced cofactors
are $12,14,16$. Each pair of the spoke cofactors $11,17,20$
is admissible with them, but the triple is impossible.

The seven cycle edges exhaust all seven peripheral capacities.
So 43 must serve all three spokes. A cyclic orientation with all spokes
toward 43 passes every unary and binary check. The triple excludes it
and all other orientations. Here $k=10-8=2$, attaining the $k+1$
bound. The rank sum after forcing is $7+2=9<10$, so this example is
visible to (1). All 32 single deletions restore feasibility, including
deletions of forces. These examples separate the tests. They leave
open whether some combination suffices for general arithmetic instances.
