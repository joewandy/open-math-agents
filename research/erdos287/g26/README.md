# G26 · What the arithmetic tests can rule out

Can separate divisibility tests show that every exact sum has a gap? We found two limits on how to combine them. Even exact knowledge of each individual test can leave an additive reconstruction impossible. And one way of measuring a tensor gives too little information to obtain the desired contradiction. **These results exclude no additional range of largest denominators.**

## Setup

Let $S$ be a set of integers with first and last terms $1<m<M$. Write $I=[m,M]$ for the integer interval. An exact sum satisfies $\sum_{s\in S}1/s=1$. A cover meets each pair $i,i+1$ in $I$. A counterexample must be both. References to the two intervals in these notes use the [historical G24 bounds](../ROADMAP.md). Larger published bounds now apply.

For example, add one function of each individual prime test. On a full cube of independently varying test values, an alternating sum cancels every term that ignores one coordinate. Yet the indicator for a single target has alternating sum of magnitude one. [Toggle](Toggle.lean) proves the cancellation and the obstruction. Whether a proposed family contains such a cube still requires a separate argument.

| Question | Outcome and scope |
|---|---|
| [A. Can many interchangeable choices help?](A.md) | The chosen restriction retains the same value locally. The projection and completion hypotheses are conditional. |
| [B. Can one prime force a determinant to vanish?](B.md) | One row can pass its divisibility test while the determinant remains a unit at that prime. The other residues still matter. |
| [C. Do arithmetic weights help?](C.md) | The cost of the tested weights absorbs the benefit certified by the selected entries. |
| [D. Can local tests be combined additively?](D.md) | The obstruction above applies on a full cube. A joint test can still use the exact total. |
| [E. How far does the comparison extend?](E.md) | The bound concerns a specified restriction. It does not bound every possible measure of the full tensor. |

[WordBound](WordBound.lean), [LocalBound](LocalBound.lean) and [Joined](Joined.lean) prove counting and scalar implications under the stated estimates. The transfer from tensors to those hypotheses remains a written argument. See [sources and scope](Sources.md).

## Reproduce the checks

The [finite controls](Controls.md) include all 16,369 endpoint-preserving sets with $2\le m<M\le15$. Five are exact, 2,553 cover, and none do both. The control records [individual tests](controls.txt) and [stress checks](stress.txt) separately. From the project root, use Python 3.12 on Linux.

```bash
python3 -IB g26/check.py --arithmetic-only
```

For the arithmetic checks and four kernel replays, use the pinned [Lean and Mathlib environment](../reproduction/README.md). From the configured Formal Conjectures directory run

```bash
lake env python3 -IB "$project/g26/check.py"
```

The [script](check.py) compares the outputs with the saved controls and all ten axiom reports with the [three-module replay](join-check.txt) and [toggle replay](toggle-check.txt). The original input names printed in the controls are retained for comparison. The files are included as [examples.txt](examples.txt) and [the 354 terms](../evidence/g25/list.txt).
