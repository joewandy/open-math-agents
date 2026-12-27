# Sources, adaptations and credit

[Return to the results](README.md)

This independent project by [@joewandy](https://github.com/joewandy) used OpenAI Codex for mathematical exploration, Lean proofs, checking and exposition. This directory records partial results. The cited researchers have not been asked to endorse this package.

## Statement and reductions

* [Formal Conjectures, Erdős 287](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/287.lean#L33-L47), copyright The Formal Conjectures Authors. [Sequence287](lean/Sequence287.lean) copies the gap definition and reuses the statement as a named proposition. The range proof imports the official definitions. It refers to the open declaration only to obtain its type.
* [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/3712a2e44f53f031dec46cd9fd199d661ca4bcd8), copyright 2026 Guillaume Baud and the Left to Solve contributors. We preserve the [upstream notice](NOTICE-LTS), [@marcusbuffett's reduction](lean/OMAReductions/R_Erdos287_erdos_287_R1.lean) and [@sloan111's parent](lean/OMAReductions/R_Erdos287_erdos_287_R1_H2_R3.lean). The parent credits David Rosa's simultaneous constraints and Peng's exclusion argument. The two further [local reductions](lean/OMAReductions/) carry their own credit lines. These are frozen inputs. Relative names need not match later public reductions.

## Arithmetic and data

* [Zed-Rez, erdos-287-lean](https://github.com/Zed-Rez/erdos-287-lean/tree/2b2ecb1022cc3bfe249d9733003d3488f2d3027f/P287). [FiniteBase](lean/FiniteBase.lean) groups and trims the earlier P287 proof, adapts StepAB to this toolchain and converts the sum to reals.
* [Sloan's original computation](https://github.com/sloan111/open-math-agents/tree/840f9ed3b14f0e3a24888ba1f75d9031333ef1a6/research/erdos287/nine-hours) supplied the numerical witnesses for the first 12,949 rows. The Lean checks and assembly are provided here. The [last partial interval](lean/FiniteEnd.lean) and [30 additional intervals](lean/LocalBand.lean) use separate witnesses. See also [Sloan's later independent work](https://github.com/sloan111/open-math-agents/tree/erdos287-adjacent-multiples/research/erdos287/day24).
* Xuyang Peng, [Denominator gaps in Egyptian fractions, a finite reduction for Erdős Problem #287](https://hexagonmath.org/pdf/2612.00039v1), especially Theorem 1.2, and [the Lean development](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef). The upper proof adapts the problem definitions, parameters, group construction, Chinese remainder theorem argument, template ordering, selection, bounds and translation. The proof changes the small-prime argument, choice of centres, least common multiple estimates and sample argument. It permits small cofactors, then uses one-prime estimates and two-divisor counts. The combined file adjusts imports and section boundaries.
* Lean 4 and Mathlib supply the proof language and libraries. The [build instructions](reproduction/README.md) pin both versions and the statement dependency.

The source code in this directory is provided under the [Apache License 2.0](LICENSE). Earlier contributions retain their notices and authorship. The bundle includes numerical witness values and Lean verification code. The linked external papers, sites and archives remain with their respective authors.
