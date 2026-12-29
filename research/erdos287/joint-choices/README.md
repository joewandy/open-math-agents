# Two choices can each work and still be incompatible

[Overview](../README.md) · [Independent test](../grid/README.md) · [Lean inspection](../lean/SevenInspect.lean)

The following two lists of denominators both give exact unit sums.

$$
\{2,4,7,14,28\}\qquad\text{and}\qquad\{2,4,6,21,28\}.
$$

Each has minimum 2 and maximum 28. The first contains 14, the second contains 21. **No exact sum with all its denominators below 35 can contain both 14 and 21.** The examples have large gaps.

## Why the two choices conflict

More generally put $q=7^e$ with $e\ge1$. Below $5q$ the possible multiples of $q$ are $q,2q,3q,4q$. By [row divisibility](../lean/Exclusion.lean), their selected weights from $(12,6,4,3)$ must sum to zero modulo 7. Use the representatives $(-2,-1,4,3)$. If the middle two occur, they contribute 3 together. Including or omitting the other two can only bring the total to a number between 1 and 6. This proves [the exclusion](../lean/Signed.lean).

[Separate examples](../lean/SevenWitness.lean) with common endpoints $2,4q$ exist at every exponent. For a putative counterexample with $3q<M<5q$, the reciprocal sum forces the start to be at most $2q-1$. Omitting either interior site forces both its neighbours to be selected. [`on_word`](../lean/SevenExample.lean) gives this alternative for the same list.

## How another row can finish the job

With all denominators at most 32, the rows of 13 and 11 forbid 13 and 22 respectively. Covering both adjacent pairs $\{13,14\}$ and $\{21,22\}$ would force both 14 and 21. The [five constraints](../lean/SevenExample.lean) thus force a missed pair. An application to a particular list still has to put those pairs inside its span.

[SharedChoice](../lean/SharedChoice.lean) checks rational combinations of constraints. [Limits](../lean/Limits.lean) describes the limit of a relaxation using only unweighted requirements to hit or miss a set. If a consistent partial assignment meets each requirement or leaves it at least two undecided sites, assigning $1/2$ to the undecided variables gives a fractional solution. The theorem also proves the converse. Exact reciprocal mass and weighted arithmetic can impose additional conditions.
