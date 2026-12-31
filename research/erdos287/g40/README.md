# G40 · Each list may miss a different pair

[Collection](../README.md) · [G39](../g39/README.md) · [G41](../g41/README.md)

A gap of three in every list does not require one pair that every list misses. This approach tests whether a **single** list can touch all the pairs between its ends.

The [row construction](Core.md) groups denominators with a common large prime factor. A legal mask records a possible subset of a row, subject to a divisibility condition. Choices in different rows must be compatible wherever two neighbouring integers need to be covered.

For $N_a=42\cdot30^{2^{2^a}}$, compare [two bounds on the first denominator](Starts.md).

* $T$ is the earliest possible start under the retained coverage constraints.
* $U$ is the latest start permitted by the reciprocal mass test on the grid, even with the coverage constraints dropped.

Any counterexample would need a single start $m$ satisfying $T\le m\le U$. If $T>U$, every list has a gap. The converse requires additional work. An overlap need not come from one compatible choice.

[The two fixed cases](Assigned.md) explain why late starts matter. [Lifting a choice](Lift.md), [exact sums near the endpoint](Sparse.md) and [separating components](Separate.md) treat different parts of the problem. See the [finite controls](controls.txt) and [start checks](starts.txt).

G40 left the sign open at both maxima. The later [G41 comparison](../g41/compare/README.md) gives $T>U+0.0065N_{8200}$ under its stated inputs. At $a=434$ this question remains open.
