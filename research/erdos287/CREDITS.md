# Sources, adaptations and credit

[Return to the results](README.md)

This independent project by [@joewandy](https://github.com/joewandy) used OpenAI Codex for mathematical exploration, Lean proofs, checking and exposition. This directory records partial results. The cited researchers have not been asked to endorse this package.

## Original G41 development · 1 January 2027

The [replay](original/REBUILD.md) identifies the exact sources and versions. See the additional [analytic notice](original/g41/formal/analytic/NOTICE), [Sloan H2 notice](original/g41/formal/h2/NOTICE) and [prime-power notice](original/g41/formal/powers/NOTICE). They describe the development before release. This collection adds the joint replay repair and documentation.

## G30 through G41

The [mathematical history](g41/HISTORY.md) separates family results, conditional analytic arguments and finite checks. The writing and verification used AI assistance throughout, including separate readings under the same operator. These readings can share errors.

* Xuyang Peng's [finite reduction, version 1](https://hexagonmath.org/2612.00039v1) and [public Lean development](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef) supply important background and specified analytic inputs. See [the exact spectral statement used](g39/Spectral.md).
* The second trace uses normalizations from Alexandru Pascadi's [large sieve paper, version 2](https://arxiv.org/abs/2404.04239v2). The [G39 sources](g39/Sources.md) discuss a separate paper by Pascadi.
* The [direct expectation bound](g39/Sieve.md) explains precisely how the proof uses the linear sieve and why it avoids relying on the numerical table in [Bordignon, Johnston and Starichkova, version 6](https://arxiv.org/abs/2207.09452v6).
* [G32 sources](g32/Inputs.md) and [G39 evidence](g39/Evidence.md) give the character and progression estimates. [Zakiev's v1.7.0 release](https://github.com/wargoblin/erdos-287-lean/releases/tag/v1.7.0) supplies the later finite-range comparison.

The presentation integrates the mathematical corrections, adapts references and scripts to this directory structure and preserves the selected Lean sources. References to earlier work describe the assumptions used in that work. We make no claim to have reverified those external libraries or established priority for the bound.

## Statement and reductions

* [Formal Conjectures, Erdős 287](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/287.lean#L33-L47), copyright The Formal Conjectures Authors. [Sequence287](lean/Sequence287.lean) copies the gap definition and reuses the statement as a named proposition. The range proof imports the official definitions. It refers to the open declaration only to obtain its type.
* [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/3712a2e44f53f031dec46cd9fd199d661ca4bcd8), copyright 2026 Guillaume Baud and the Left to Solve contributors. We preserve the [upstream notice](NOTICE-LTS), [@marcusbuffett's reduction](lean/OMAReductions/R_Erdos287_erdos_287_R1.lean) and [@sloan111's parent](lean/OMAReductions/R_Erdos287_erdos_287_R1_H2_R3.lean). The parent credits David Rosa's simultaneous constraints and Peng's exclusion argument. The two further [local reductions](lean/OMAReductions/) carry their own credit lines. These are frozen inputs. Relative names need not match later public reductions.

## Arithmetic and data

* [Zed-Rez, erdos-287-lean](https://github.com/Zed-Rez/erdos-287-lean/tree/2b2ecb1022cc3bfe249d9733003d3488f2d3027f/P287). [FiniteBase](lean/FiniteBase.lean) groups and trims the earlier P287 proof, adapts StepAB to this toolchain and converts the sum to reals.
* [Sloan's original computation](https://github.com/sloan111/open-math-agents/tree/840f9ed3b14f0e3a24888ba1f75d9031333ef1a6/research/erdos287/nine-hours) supplied the numerical witnesses for the first 12,949 rows. The Lean checks and assembly are provided here. The [last partial interval](lean/FiniteEnd.lean) and [30 additional intervals](lean/LocalBand.lean) use separate witnesses. See also [Sloan's later independent work](https://github.com/sloan111/open-math-agents/tree/erdos287-adjacent-multiples/research/erdos287/day24).
* Xuyang Peng, [Denominator gaps in Egyptian fractions, a finite reduction for Erdős Problem #287](https://hexagonmath.org/pdf/2612.00039v1), especially Theorem 1.2, and [the Lean development](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef). The upper proof adapts the problem definitions, parameters, group construction, Chinese remainder theorem argument, template ordering, selection, bounds and translation. The proof changes the small-prime argument, choice of centres, least common multiple estimates and sample argument. It permits small cofactors, then uses one-prime estimates and two-divisor counts. The combined file adjusts imports and section boundaries.
* [Sloan's day 27 witnesses](https://github.com/sloan111/open-math-agents/blob/cc705481dd87ac689b74a6c1aa26f9a39122944b/research/erdos287/day27/certificate.txt) supplied the additional 3,495 prime pairs and modular data through the 5,109-digit endpoint. [Our Lean assembly](lean/Day27Conclusion.lean) checks them and reuses earlier rows. [First](lean/First.lean) reuses Sloan's terminal primes with a larger cofactor cap. The subsequent [23 records](evidence/g24/certificate.txt) were found separately. Sloan's [later report](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md) gives additional upper-range work outside this assembly.
* [OpenAI's family 380 scope note](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/380.md) motivated the rational certificate format in [SharedChoice](lean/SharedChoice.lean). The local proof uses its own implementation.
* Lean 4 and Mathlib supply the proof language and libraries. The [build instructions](reproduction/README.md) pin both versions and the statement dependency.

## G26–G29

OpenAI Codex carried out exploration, implementation, proofs, validation and drafting under the project owner's direction. G29 used two isolated proposal programs with a common author. The separate verifier checked arithmetic and relied on the Lean replay for primality. Neither this process nor a kernel replay constitutes external peer review.

* [G26 references](g26/Sources.md) distinguish the underlying mathematical literature from the conditional comparisons proved here.
* The supplements reuse this collection's exclusion, prime-power and reciprocal-sum results. G27 retains the earlier notices in [its own directory](g27/README.md). The G28 and G29 written arguments cite their analytic inputs separately.
* We compare with [Sloan's day 29 report](https://github.com/sloan111/open-math-agents/blob/b02d7595d7f590ced9a4f750cbacb2d162cdbc01/research/erdos287/day29/report.md) and [Vasil Zakiev's certificate](https://github.com/wargoblin/erdos-287-lean/tree/v1.4.0). These comparisons do not import their new proof bundles. Zakiev credits Wankang Chen for the prime-power construction and use of overlapping intervals. The [earlier references](https://github.com/wargoblin/erdos-287-lean/blob/v1.4.0/README.md) give further background.

The source code in this directory is provided under the [Apache License 2.0](LICENSE). Earlier contributions retain their notices and authorship. The bundle includes numerical witness values and Lean verification code. The linked external papers, sites and archives remain with their respective authors.
