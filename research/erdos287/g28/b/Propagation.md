# B · Moving the first denominator

On the model tested here propagation reaches exactly the largest feasible start. It does not force a contradiction at every maximum. This makes the implementation useful for testing proposed extra constraints.

## The precise relaxation

Retain disjoint highest-power rows above $\sqrt M$, at different prime bases, each with all masks of inverse sum zero modulo its prime. Retain a chosen set of contacts $(x,x+1)$ whose sites belong to those rows. Choose a first position $m$ with

$$
       l=\lfloor13533M/100000\rfloor+1\le m\le u_0=\lceil10M/27\rceil .
$$

Both endpoints must be selected, no earlier positions may be used and all retained contacts starting at $x\ge m$ must be covered. The remaining sites may all be selected. This forgets the exact mass and every unused arithmetic constraint. A satisfying assignment certifies only this relaxation.

Fix a current bound $u$. Require only the contacts with $x\ge u$. Assign each to a selected end. For a row with demands $D$ use the maximum possible minimum of a whole mask containing $D$, measuring positions in denominators. Use $M$ for the empty demand and zero for impossibility. Demand $M$ itself on its row, if any. Take the minimum of all these bounds and $u$. Descend from it until reaching a free position or a position where adding the demand for the first site on its own row still permits that start. No answer above 1 gives zero. Take the maximum over the branches. A contact already served by a demand requires no further assignment.

On a fixed branch the bounds are necessary. Conversely take one maximizing mask per row, including the extra first-site demand when needed. Choose an empty mask on unused rows. All the chosen sites are at least the proposed start. Disjointness and the free positions give a single assignment meeting all demands. This proves that the computed bound is the exact best start for that round, before imposing $l$.

Every feasible start below the old bound survives by orienting the active contacts using its own word. A strict fall activates any newly compulsory contacts. A fixed point uses the exact contacts required at that start, so supplies a witness in the model. A fall below $l$ rejects the model. Termination follows by integer descent. No claim here uses a new word in the middle of a conjunction.

## Checks

[The implementation](propagate.py) compares every round to a separate solver which fixes the start first and searches whole masks directly. It also checks the final start against the static problem with all its active contacts. For comparison a weaker filter asks only for individual possible ends, allowing a different choice of mask at each contact.

| Maximum | Row powers or scope | Individual test | Propagation | Explanation |
|---:|---|---:|---|---|
| 18 | 9, 7, 13 | 0 | 7 → 0 | The contact 13,14 cannot be covered |
| 172 | 17, 19, 23, 47, 59 | 64 | 64 → 46 | At 50 individual tests pass and the whole masks fail |
| 610 | 281, 47, 53, 239 | 226 | 226 → 188 | Three contacts already exclude 189 |
| 1071 | 89, 107, 1069 | 321 | 397 → 267 | Reusing a position in adjoining edges is allowed |
| 149 | Sweep | 0 | 56 → 23 → 0 | Newly active edges reject |
| 155 | Sweep | 29 | 58 → 29 → 23 | All active edges are satisfied at 23 |

[All results](checked.txt) include the deterministic sweep $48\le M\le256$ using every ordinary row $p>\sqrt M$ with 4 to 13 sites and all internal contacts between those rows. Of 209 maxima, 76 reach a fixed point at or above $l$, 133 reject. Six in each class require two strict decreases. The small examples are controls inside earlier exclusions.

A uniform exclusion would require more constraints to rule out surviving fixed points. Increasing the number of examples alone does not address that requirement.
