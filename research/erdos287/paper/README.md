# Can a counterexample be shortened?

[Roadmap](../ROADMAP.md) · [Arithmetic check](../evidence/g24/cuts/audit.txt) · [Separate rows](../separate-rows/README.md)

## A possible descent, on paper

Suppose a list with no gap of size 3 exists. Choose one of minimum width $M-A$. A shorter list with distinct entries above one, the same exact sum and gaps at most two would give a contradiction. Cutting off an endpoint destroys the exact sum. There are two further problems even before attempting a final adjustment.

Let $G$ be a multiple of every prime power through $\sqrt M$. After cancelling $G/n$ for any $n\le M$, at most one prime remains in the denominator. Indeed two distinct missing prime powers would have product greater than $M$. Group the sites by that remaining prime and keep the integral sites separate.

If $G\sum_{n\in S}1/n$ is an integer, each group's contribution after scaling is an integer. Its reduced denominator is a power of its own prime and coprime to the denominators of all other groups. Deleting whole groups therefore preserves integrality. Inside a shorter interval we can retain the groups supported entirely inside it, then add every available divisor of $G$.

* Two adjacent sites may now be uncovered. Filling them can require restoring a deleted group.
* Even a complete cover with integral scaled sum needs an argument to achieve sum exactly one while keeping the required choices. A proof that preserves selected and omitted sites on prime squares would still leave ordinary primes to handle. The [independent test](../grid/README.md) alone gives no such adjustment.

This is a proposed descent. The joined Lean proof uses no general repair assumption, no unproved distribution estimate and no abc conjecture.

## A concrete obstruction checked in Lean

Take $p=65228227$, $q=63212707$, $A=7p=456597589$ and $M=22q=1390679554$. Impose only the four prime rows for $p,q,r=16p+1,s=14q-1$. In this partial test each selected row must pass its divisibility rule and every adjacent pair must be covered.

1. [Anchors](../lean/Anchors.lean) shows every subinterval of $[A,M]$ whose full reciprocal sum is at least one includes the whole strip from $s$ to $r$. The primes $r,s$ each have only one multiple available. Both must be omitted. This forces $16p$ and $14q$.
2. [Score](../lean/Score.lean) checks the remaining arithmetic. After clearing cofactors with $\operatorname{lcm}(1,\ldots,22)$, reduction modulo 13 fixes each positive quotient at 3. Modulo 7 the left row must include $7p$ and omit $14p$. Modulo 11 the right row must include $22q$. Both original endpoints are compulsory, even if one chooses all the sites again.
3. [Witness](../lean/Witness.lean) gives a cover passing the four tests with reciprocal sum greater than one. Adding the fifth prime $14p-1$ forces $14p$ to be selected. [Restore](../lean/Restore.lean) proves the contradiction for every choice.

This example lies within the proved prefix. It explains why these two separated obstructions can survive every cut in a partial system. The fifth prime eliminates them here. We still need a reason that an extra obstruction must exist in general.
