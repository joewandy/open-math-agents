# Erdős 287 · Gaps in Egyptian fractions

**Partial results through G41 · 1 January 2027 · [@joewandy](https://github.com/joewandy) with OpenAI Codex**

Write one as a sum of distinct unit fractions with denominators $1<n_1<\cdots<n_k=M$. Must two successive denominators differ by at least three? In $1/2+1/3+1/6=1$ the jump from 3 to 6 skips both 4 and 5. We ask whether **every** such list skips some pair of consecutive integers inside its span.

**Erdős 287 remains open.** The [original G41 Lean development](original/README.md) rules out every maximum above an explicit threshold, including the threshold itself. For Sloan’s interval problem the lower endpoint now reaches 6,634 digits. A [fresh Lean kernel check](original/replay/README.md) passed all 33 joint targets, including the reduction to the remaining middle interval. That interval is still open.

[Roadmap](ROADMAP.md) · [Download the sources](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-g41b/research/erdos287/Erdos287-source.zip) · [Reproduce the checks](reproduction/README.md) · [Verification record](PROGRESS.md) · [Credits](CREDITS.md)

## G41b · A paused alternative

This branch also includes [G41b](g41/G41b.md), an incomplete attempt to obtain the same upper bound without spectral theory or the generalized Riemann hypothesis. The [new conditional Lean reduction](g41/joint/formal/README.md) gives two sufficient lower bounds on composite scores. Both remain open on the actual integers. The [countermodel](g41/joint/Tests.md) explains what the current pair estimates miss.

[Check the alternative](g41/G41b-reproduction.md) · [Read the original verified argument](https://github.com/joewandy/open-math-agents/tree/erdos287-verified/research/erdos287/original)

## A pair beyond the last possible start

An exact list can start surprisingly late. For one of the test maxima it can begin at $0.36M$. A pair missing below the first term gives no gap. [G41](g41/README.md) puts the missing pair beyond $M/e$ for all sufficiently large $M$. Even the sum of **every** reciprocal after the pair is then less than one. The list must cross the pair.

The [corrected written argument](g41/Theorem.md) applies to every integer $M\ge 2^{2^R}$ with $R=10000\cdot4083\cdot(11\cdot2^{4079})^2$. This reduces the third natural logarithm of the sufficient cutoff from **7,875.64 to 5,676.65** in this project. For [one family of attainable maxima](g41/family/README.md) it brings in exactly 3,172 more integer indices. The smaller test at index 434 remains open here.

[Corrections and assumptions](g41/Review.md) · [Arithmetic proofs](g41/Additional.md) · [Lean coverage](g41/LEAN.md) · [Reproduce G41](g41/REPRODUCE.md) · [G30 through G40](g41/HISTORY.md)

The [earlier conditional proof](g41/LEAN.md) used a sample and six inequalities. The [subsequent proof](original/g41/formal/analytic/G41ClosedReadout.lean) supplies the upper result using a pinned external library. It relies on spectral estimates and a proof chain through Dirichlet GRH. See [the verification record](original/README.md) and [instructions for the original proof](original/REBUILD.md).

## Two earlier results

* **[G28 · Many missed pairs at every large scale](g28/README.md).** For every integer $X\ge 2^{17000}$ there is an $M$ with $X\le M<1181X$ that actually ends a sum of one. Every such sum ending at that $M$ misses more than $0.01033M$ consecutive pairs between its first and last terms. This guarantees at least one such $M$ in each window. The proof allows other maxima in the same window to behave differently.
* **[G29 · An internal gap even with a late start](g29/README.md).** For example, every exact sum with $2^{44497}\le M\le\lfloor 2.718281828\cdot2^{44497}\rfloor$ has a gap of at least three. [Lean checks the gap](g29/lean/G29Audit.lean). A [separate written argument](g29/Flexibility.md) gives an exact sum beginning at or above $M/3$ for more than 99.562% of the integers in this particular interval. That existence argument remains open to review. It explains why a proof depending only on an early start would miss many cases.

A proof for a selected interval can work even when there are unproved cases below it. The 13,396-digit upper end of the example is **not** a continuous cutoff.

## What overlaps earlier work?

The table compares ranges for the original unit-sum question. Each continuous cutoff is one particular integer. The number of digits alone never specifies that integer.

| Result | What it covers |
|---|---|
| [G27](g27/README.md) | Adds 38 consecutive intervals to our 5,118-digit endpoint, reaching a 5,120-digit cutoff. |
| [Sloan, 29 December](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md) | Reports continuous coverage through a 6,064-digit cutoff, using an earlier finite result. Also revises the large-denominator bound. |
| [Vasil Zakiev, v1.4.0](https://github.com/wargoblin/erdos-287-lean/blob/v1.4.0/Lean/Erdos287.lean) | Gives a continuous proof through $\lfloor16\cdot1650572839673^{541}/3\rfloor$, a 6,611-digit integer. |
| [Zakiev, v1.7.0](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.7.0) | Reports a later 6,622-digit continuous bound. This concerns the finite lower range. |
| [G29](g29/Theorem.md) | The wider G24 interval and the intervals beginning at $2^{19937}$ and $2^{21701}$ lie below Zakiev's endpoint. The intervals beginning at $2^{23209}$ and $2^{44497}$ lie above it. G23 already covered most of the former. |

The **49.41%** figure in G29 compares an exclusion with the first interval left by **our G27 assembly**. That whole interval now lies below the cited external cutoffs. This percentage measures neither worldwide progress nor the fraction of the conjecture solved. These comparisons use the published statements. The external proof archives were not rebuilt for this release. We make no priority claim.

## Limits of local tests

[G26](g26/README.md) examines what is lost when prime tests are combined. It includes two formal obstructions to particular proof strategies, a small exhaustive enumeration and four stages of kernel replay. [G29's controls](g29/Tests.md) illustrate another pitfall. Two requirements that conflict for a fixed first term can become compatible when the list starts earlier.

## Earlier finite proof and the day 27 supplement

The original 500-module collection and the standalone day 27 proof remain available unchanged. Here $U=5^{24}2^{16945}$ is the historical 5,118-digit endpoint.

[Download the small ZIP](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-g41b/research/erdos287/day27/Erdos287-Day27.zip) · [Read the guide](day27/README.md) · [View the Lean proof](day27/ExtendDay27.lean#L1019)

The proof starts at Sloan's 5,109-digit cutoff and reaches the 5,118-digit bound $U$ above. It imports only Mathlib. `Gap287.Day27.gap` gives two consecutive denominators that differ by at least three. [The comparison with Sloan's bounded problem](day27/ExtendDay27.lean#L991) shows that raising its lower cutoff to $U$ leaves an equivalent problem. This file covers the final 24 intervals of the existing finite proof.

## Historical G24 bounds in the 500-module collection

This table explains the inputs to the later proofs. See the comparisons above for newer exclusions.

Write $M$ for the last denominator. Define

$$
d=1+2675\cdot 2^{17000}\operatorname{lcm}(1,\ldots,320),\qquad
T=2^{2^{4096k^{10}}},\quad k=145\cdot2^{400000000000}.
$$

| Region | What the joined Lean proof establishes |
|---|---|
| $M\le U$ | The [finite proof](finite-proof/README.md) uses Sloan's day 27 data and a [new test for entire rows of multiples](new-ranges/README.md). |
| $U<M<12196d$ | First interval left by G24. |
| $12196d\le M\le12220d$ | A chain of three [shared factors](new-ranges/Contacts.md) excludes the interval. Both endpoints have 5,265 digits. |
| $12220d<M<T$ | Second interval left by G24. [Three further intervals](middle-range/README.md) inside it are proved separately. |
| $T\le M$ | The [upper proof](upper-proof/README.md) finds consecutive forbidden sites for every such maximum. |

[`Final.actual`](lean/Remainder.lean#L45) proves that settling the original problem is equivalent to proving the gap on the two intervals left by G24. [`Final.location`](lean/Remainder.lean#L54) applies directly to a hypothetical counterexample. These are the bounds of this assembly. [Sloan reports a stronger upper bound separately](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md).

## What might bridge the gap?

* [A single covering set](grid/README.md) characterises the independent prime test. An actual unit sum satisfies further restrictions. [A small example](joint-choices/README.md) explains why two individually possible choices can be incompatible.
* [Separated prime rows](separate-rows/README.md) can force matching choices even on distant parts of the interval. A 354-term exact sum shows why some pairs survive. The missing step is to force another incompatible choice in every surviving case.
* [Prime powers](prime-power-theorem/README.md), [attempts at induction](negative-results/README.md) and [endpoint repair](paper/README.md) explain the scope of three other approaches. The last is a research discussion.

## How to check or reuse this work

For G41 start with the [arithmetic and replay instructions](g41/REPRODUCE.md). For the earlier collection start with [Recheck.lean](lean/Recheck.lean) for the statements or the [small example at 50](finite-proof/README.md) for the method. The proof uses the **type** of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/287.lean#L33-L47). No proof of the conjecture is assumed.

Run `python3 reproduction/check.py --sources-only` here to check the [500 main Lean sources](reproduction/sources.tsv). See the [instructions](reproduction/README.md) for kernel replay and independent arithmetic checks. The research used OpenAI Codex. [Credits](CREDITS.md) identify the earlier results, numerical witnesses and adapted code.
