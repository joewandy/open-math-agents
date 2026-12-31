# How the argument developed from G30 to G41

[Main result](README.md) · [Full roadmap](../ROADMAP.md) · [Lean coverage](LEAN.md)

The same list must satisfy three requirements. Its reciprocal sum is one, its last denominator is the prescribed maximum, and, to violate the conjecture, it must touch every consecutive pair between its ends. Earlier stages isolated two useful ways to use those requirements.

## Find a pair and force the list to cross it

A position $z$ is useful if every admissible list misses $z$ and $z+1$ **and** the list starts before them. A restriction on the first term can make a relatively low pair useful. Moving the pair far enough to the right removes the need for such a restriction.

The table describes written arguments with the inputs and qualifications in the links. Write $L_3(M)=\log\log\log M$. All logarithms are natural. A family claim applies to the indicated members only.

| Stage | What it supplied | Remaining issue at that stage |
|---|---|---|
| [G30](../g30/Sharp.md) | [Many pairs from one distance](../g30/Count.md) and [a test for conflicting prime rows](../g30/Panel.md). | The exceptional maxima can still matter. |
| [G31](../g31/Exact.md) | For prescribed starts in a central interval, a grid of nearby rational sums shares the minimum number of missed pairs with the unit sum. | That minimum can still be zero by these tests. |
| [G32](../g32/Theorem.md) | For $L_3(M)\ge300$, compulsory omissions above $0.16M$ cover early starts. A row restriction covers $7\cdot131^r$ at that scale. | Later starts at other maxima. |
| [G33](../g33/Theorem.md) | At $L_3(X)\ge300$, a run of at least $0.04X$ consecutive safe integers inside each $[X,2X]$. | The maximum of interest might lie outside the run. |
| [G34](../g34/Theorem.md) | A prescribed attainable family $9\cdot3769^r$ at $L_3(M)\ge300$. | The terminal row is special to the family. |
| [G35](../g35/Theorem.md) | An all-start argument above a uniform cutoff with $L_3(M_0)\approx7875.64$. [G39](../g39/marks/Return.md) revisits the analytic application. | The cutoff misses both later test cases. |
| [G36](../g36/Theorem.md) | Omissions above $0.139M$ at $L_3(M)\ge65$, covering $22\cdot485432477^r$ there. | A lower scale comes with a weaker location guarantee. |
| [G37](../g37/Weights.md) | A [test of shared divisors](../g37/Shared.md) for the two prescribed maxima $N_{434}$ and $N_{8200}$. | No new maximum excluded. |
| [G38](../g38/Theorem.md) | For $10\cdot3181^r$, the highest power of 3181 forces a start at or below $0.3M$. | The proposed prime estimate needed justification. |
| [G39](../g39/README.md) | A paper argument for a common pair above $0.332M$, sufficient for G38 at the stated scale. | At $N_{8200}$ an exact list can start at $0.36M$. |
| [G40](../g40/README.md) | Separate lower and upper bounds on a possible first term. The omitted pair can vary from list to list. | The two bounds needed to be put in order. |
| [G41](Theorem.md) | The new uniform cutoff has $L_3(M_0)\approx5676.65$. A common pair beyond $M/e$ works for every possible start. | The full analytic application needs review. $N_{434}$ remains open. |

## Allow different lists to fail at different pairs

For example, suppose the only legal choices for the middle entries of a list produce either $(2,3,6,7)$ or $(2,3,4,7)$. The first misses 4 and 5. The second misses 5 and 6. Both have a jump of three, although no one pair witnesses both jumps. This is a toy coverage example. The two lists do not have reciprocal sum one.

[G40](../g40/Starts.md) tests whether a single simultaneous choice can possibly cover all the required pairs while leaving room to reach unit mass. [G41](compare/README.md) gives a strict separation of the two bounds at $N_{8200}$, using a common pair with special prime factors. Whether a more general argument allowing different lists to miss different pairs can settle smaller maxima remains an open question here.

## Scope of this edition

The earlier notes are selected mathematical background. They retain their original parameter choices, examples and historical qualifications. They omit working logs, searches for candidate coefficients, administrative records and separate external proof builds. For G41, use [the corrected statement](Theorem.md), [correction record](Review.md), [finite arithmetic supplement](Additional.md) and [executable checks](REPRODUCE.md) together. The [Lean inventory](LEAN.md) specifies the formal scope.
