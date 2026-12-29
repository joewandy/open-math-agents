# Erdős 287 · Gaps in Egyptian fractions

**Partial results in Lean 4 · 29 December 2026 · [@joewandy](https://github.com/joewandy)**

Write 1 as a sum of distinct unit fractions with increasing integer denominators greater than 1. Must two successive denominators differ by at least 3? For example, $1/2+1/3+1/6=1$ and the jump from 3 to 6 has size 3.

**The conjecture remains open.** We prove the gap for every maximum denominator through the 5,118-digit number $U=5^{24}2^{16945}$, on several further intervals and above an explicit upper threshold. The uncovered region is still enormous.

[Roadmap](ROADMAP.md) · [Download the sources](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-verified/research/erdos287/Erdos287-source.zip) · [Reproduce the checks](reproduction/README.md) · [Verification record](PROGRESS.md) · [Credits](CREDITS.md)

## Check the last 24 intervals in one file

[Download the small ZIP](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-verified/research/erdos287/day27/Erdos287-Day27.zip) · [Read the guide](day27/README.md) · [View the Lean proof](day27/ExtendDay27.lean#L1019)

The proof starts at Sloan's 5,109-digit cutoff and reaches the 5,118-digit bound $U$ above. It imports only Mathlib. `Gap287.Day27.gap` gives two consecutive denominators that differ by at least three. [The comparison with Sloan's bounded problem](day27/ExtendDay27.lean#L991) shows that raising its lower cutoff to $U$ leaves an equivalent problem. This file covers the final 24 intervals of the existing finite proof.

## Where a counterexample could lie

Write $M$ for the last denominator. Define

$$
d=1+2675\cdot 2^{17000}\operatorname{lcm}(1,\ldots,320),\qquad
T=2^{2^{4096k^{10}}},\quad k=145\cdot2^{400000000000}.
$$

| Region | What the joined Lean proof establishes |
|---|---|
| $M\le U$ | The [finite proof](finite-proof/README.md) uses Sloan's day 27 data and a [new test for entire rows of multiples](new-ranges/README.md). |
| $U<M<12196d$ | This is the first interval still to be settled. |
| $12196d\le M\le12220d$ | A chain of three [shared factors](new-ranges/Contacts.md) excludes the interval. Both endpoints have 5,265 digits. |
| $12220d<M<T$ | This is the second interval still to be settled. [Three further intervals](middle-range/README.md) inside it are proved separately. |
| $T\le M$ | The [upper proof](upper-proof/README.md) finds consecutive forbidden sites for every such maximum. |

[`Final.actual`](lean/Remainder.lean#L45) proves that settling the original problem is equivalent to proving the gap on the two open intervals. [`Final.location`](lean/Remainder.lean#L54) applies directly to a hypothetical counterexample. These are the bounds of this assembly. [Sloan reports a stronger upper bound separately](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md).

## What might bridge the gap?

* [A single covering set](grid/README.md) characterises the independent prime test. An actual unit sum satisfies further restrictions. [A small example](joint-choices/README.md) explains why two individually possible choices can be incompatible.
* [Separated prime rows](separate-rows/README.md) can force matching choices even on distant parts of the interval. A 354-term exact sum shows why some pairs survive. The missing step is to force another incompatible choice in every surviving case.
* [Prime powers](prime-power-theorem/README.md), [attempts at induction](negative-results/README.md) and [endpoint repair](paper/README.md) explain the scope of three other approaches. The last is a research discussion.

## How to check or reuse this work

Start with [Recheck.lean](lean/Recheck.lean) for the statements or the [small example at 50](finite-proof/README.md) for the method. The proof uses the **type** of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/287.lean#L33-L47). No proof of the conjecture is assumed.

Run `python3 reproduction/check.py --sources-only` here to check the [500 main Lean sources](reproduction/sources.tsv). See the [instructions](reproduction/README.md) for kernel replay and independent arithmetic checks. The research used OpenAI Codex. [Credits](CREDITS.md) identify the earlier results, numerical witnesses and adapted code.
