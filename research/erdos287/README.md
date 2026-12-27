# Erdős 287 · Gaps in Egyptian fractions

**Partial results in Lean 4 · 27 December 2026 · [@joewandy](https://github.com/joewandy)**

**The conjecture remains open.** We verified the gap through a 4,067-digit endpoint and from a much larger threshold onward. A single Lean theorem identifies the exact interval left to prove.

[Read the roadmap](ROADMAP.md) · [Check the proofs](reproduction/README.md) · [Download the source bundle](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-verified/research/erdos287/Erdos287-source.zip) · [Credits](CREDITS.md)

## The question

Write 1 as a sum of distinct unit fractions with increasing integer denominators greater than 1. Must two successive denominators differ by at least 3?

For example, $1/2+1/3+1/6=1$. The jump from 3 to 6 has size 3. A counterexample would have to get all the way from the smallest denominator to the largest, $M$, without skipping two adjacent integers.

## What is proved

| Largest denominator | Result | Lean entry point |
|---|---|---|
| $M \le U$ | The gap is at least 3. The endpoint $U$ has 4,067 decimal digits. | [Finite proof](finite-proof/README.md) · [`lower`](lean/Conclusion.lean#L28) |
| $U < M < T$ | The entire question is equivalent to its restriction to this open interval. | [What remains](middle-range/README.md) · [`original_iff`](lean/Conclusion.lean#L37) |
| $T \le M$ | The gap is at least 3. A single forbidden pair works for every list with this maximum. | [Upper proof](upper-proof/README.md) · [`upper`](lean/PriorUpper.lean#L27409) |

Here $X=\lfloor 1116544\cdot 2^{13475}/1000000\rfloor$. The [exact endpoint](lean/LocalBand.lean#L390-L398) satisfies $4770660693X\le U<4770660694X$. The upper threshold is $T=2^{2^{4096k^{10}}}$ with $k=145\cdot 2^{400000000000}$. Both endpoints are included in the verified ranges.

These are the endpoints of **this proof**. [Sloan's separate calculation](https://github.com/sloan111/open-math-agents/tree/erdos287-adjacent-multiples/research/erdos287/day24) reports a longer continuous range. We use the earlier Sloan certificate and a different extension. No priority or record claim is intended.

## Two results about possible routes through the middle

* [A necessary prime-power condition](prime-power-theorem/README.md). At sufficiently large scales, absence of a specified pair of neighbouring integers would give exponentially many actual counterexamples. We prove this implication without establishing that the pair is ever absent.
* [Doubling and its limits](negative-results/README.md). A suitable pair of primes lets one double a verified interval. Infinitely many starting primes defeat any fixed finite choice of multipliers and exponents. The question of success at every scale remains open.

## Checking the work

The [inspection file](lean/Inspect.lean) restates the conclusions and checks their axioms. The proof uses the **type** of the [original conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/287.lean#L33-L47). No proof of the open conjecture is assumed.

The [source inventory](reproduction/sources.tsv) covers 386 Lean files. From this directory, check the files with `python3 reproduction/check.py --sources-only`. For kernel replay, follow the [build instructions](reproduction/README.md). [Progress and checks](PROGRESS.md) distinguishes local verification from Left to Solve submissions.

This independent research used OpenAI Codex. The [attribution notes](CREDITS.md) identify the earlier arguments, data and adapted code.
