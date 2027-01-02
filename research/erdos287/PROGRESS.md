# Progress and verification record

## 1 January 2027 · G41b is paused

[The alternative upper argument](g41/G41b.md) has a [conditional Lean reduction](g41/joint/formal/README.md). Its proposed lower bounds require a further estimate on the actual integers. It leaves both [original endpoints](original/README.md) unchanged.

## 1 January 2027 · The two ends of the interval

The [G41 snapshot](original/README.md) includes a kernel replay of 38 upper targets and a separate replay of 3,850 prime-power witness rows. The [joint replay](original/replay/README.md) then checked all 33 named targets with their dependencies in one Lean 4.35.0 environment. The [complete log](original/evidence/joint.log) and [driver](original/replay/join-repaired.sh) are included. The [remaining interval](original/g41/formal/analytic/G41Joint.lean) retains the original subset and full-interval mass conditions of Sloan’s H2. The external library used here places this result outside the standard Left to Solve submission format.

## 31 December 2026 · G30 through G41

[The prior edition](https://github.com/joewandy/open-math-agents/tree/d6b3137aa11a5d3a12f56441d4303fbdf15326fe/research/erdos287) ended at G29. This edition adds selected mathematical notes and source files, with the G41 paper proof and corrections, formal deductions and reproducible calculations. The earlier 500 modules, earlier supplements and day 27 archive retain their original contents.

| Evidence | Scope of the check |
|---|---|
| [Cutoff arithmetic](g41/bounds.py) | Exact comparisons at the first covered index for each tower, plus bounds on the two triple logarithms, the location and the surplus. |
| [Finite calculations](g41/REPRODUCE.md) | Eight G41 outputs and twelve earlier comparison outputs reproduced in offline non-root containers. The two integrations share the fixed table and level trace. |
| [Lean 4.33.1](g41/lean-results.txt) | The 24-module G41 proof and dependency set had 171 matching axiom reports and 25 kernel replays. The inclusive run had 67 proof modules, 343 reports and 69 replays including both fresh imports. |
| [Written proof](g41/Theorem.md) | Read with the [corrections](g41/Review.md) and [arithmetic supplement](g41/Additional.md). Analytic estimates and their use in the full sum remain paper arguments. |

The [verification guide](g41/LEAN.md) specifies the hypotheses. This release does not repeat the entire earlier proof library or third-party builds. The reviews were AI-assisted. Independent human review and mathematical priority remain unestablished. Erdős 287 remains open here.

## 30 December 2026 · G26 through G29

These supplements accompany the [existing collection](https://github.com/joewandy/open-math-agents/tree/3aed025906451f0923f2048fbb780d667c225023/research/erdos287). The original 500 modules and the day 27 archive are unchanged. The supplemental checks used Lean 4.33.1 and the same pinned Mathlib as the earlier release. See the [replay commands](reproduction/README.md).

| Part | Check | Main limit |
|---|---|---|
| [G26](g26/README.md) | Four kernel replays, ten axiom reports, exhaustive small controls and stress tests | The tensor applications require additional mathematical hypotheses. |
| [G27](g27/README.md) | 38 interval boundaries, standalone kernel replay and five matching axiom reports on fresh import | Extends this collection's previous cutoff. Both external results in the [comparison](README.md) reach further. |
| [G28](g28/README.md) | 34 modules including the dependencies and audit, ten arithmetic checks | The quantified scale theorem is existential in the largest denominator. The written construction for late starts is separate. |
| [G29](g29/README.md) | 12 kernel replays including a fresh import, arithmetic checks and regenerated Lean inputs | The ordered gap is formal. Existence with a late start uses the [written proof](g29/Flexibility.md). |

Counts refer to the checks for each part separately. They include common dependencies. The [integer comparisons](reproduction/ranges.py) check which endpoints overlap. An interval extending beyond another author's continuous bound need not be new in the literature. No external peer review is claimed.

## Earlier checks


**29 December 2026.** These are partial results. The [original problem](README.md) and the [independent prime question](grid/README.md) remain open. The research branch is separate from the Left to Solve review process.

## Standalone check of the last 24 intervals

[ExtendDay27.lean](day27/ExtendDay27.lean) proves the gap for exact reciprocal sums from Sloan's day 27 endpoint through $5^{24}2^{16945}$. It also compares the two lower cutoffs in his bounded integer problem. The [optional check](day27/match/MatchDay27.lean) applies the equivalence to [the accepted declaration](https://github.com/lefttosolve2/open-math-agents/blob/ffebb1318fba23eb53bdfc17e93a91486048fb0e/reductions/Erdos287.erdos_287.R1.H2.R3.H3.R2.H2.R1.lean#L31-L44) directly.

We checked the standalone proof before loading the four upstream reductions. All six modules, including the comparison, passed kernel replay in Lean 4.33.1. The five axiom reports used only `propext`, `Classical.choice` and `Quot.sound` or a subset. The [guide](day27/README.md) gives the statement, attribution and check command. These two files sit outside the 500-module build below. The interval covered is unchanged.

## Main proof collection

The main proof collection retains all 386 earlier Lean files byte for byte and adds 114. [The inventory](reproduction/sources.tsv) gives a SHA-256 hash and source group for each module. See the [roadmap](ROADMAP.md) for the mathematical dependencies.

* G22 gives [the covering-set criterion](grid/README.md).
* G23 checks the [day 27 data](lean/Day27Inspect.lean) and adds [three intervals](middle-range/README.md) for exact lists. The companion G23a work includes [joint restrictions](joint-choices/README.md).
* G24 reaches $U=5^{24}2^{16945}$, proves [a shared-factor obstruction](new-ranges/Contacts.md) and joins a further closed interval to the [upper result](upper-proof/README.md). The [cut example](paper/README.md) explains a limitation of endpoint repair.
* G25 proves [a restriction on separated rows](separate-rows/README.md). The family of large examples is a [paper argument](separate-rows/Scale.md). The [354-term list](evidence/g25/list.txt) tests the method and has gaps greater than two.

## Local evidence for the update

The staged Lean builds used the pinned toolchain in the [instructions](reproduction/README.md). The original stage totals below include shared modules. Source and build manifests were checked against the stored stage records. Each replayed module passed `leanchecker`. The reports permit only `propext`, `Classical.choice` and `Quot.sound`.

| Original stage | Modules | Axiom reports |
|---|---:|---:|
| Day 27 numerical rows | 58 | 7,226 |
| Day 27 assembly | 3 | 55 |
| G24 continuous interval | 7 | 114 |
| Shared-factor theorem | 10 | 196 |
| Four-prime interval | 6 | 52 |
| Endpoint tests | 5 | 46 |
| Joined theorem and fresh import | 2 | 20 |
| G25 comparison and concrete exclusion | 7 | 70 |

In preparing this release we rebuilt the 28 distinct G24 modules from the published sources against previously checked dependencies. They passed kernel replay with 417 reports. Two inspection modules have distinct filenames to avoid collisions. The following targets were also compiled and replayed from source in fresh non-root containers using [the portable checker](reproduction/check.py).

| Target | Modules | Axiom reports |
|---|---:|---:|
| `grid` | 6 | 10 |
| `joint` | 15 | 66 |
| `second-digit` | 6 | 18 |
| `separate` | 13 | 93 |

All six [independent arithmetic outputs](reproduction/evidence.py) matched. This release combines the staged checks and the fresh replays. We did not repeat the entire 500-module build in a single invocation. The example search and the existence argument at arbitrary size have different evidential status.

## Earlier work through 27 December

* **21 December.** The earlier [finite proof in PR #333010](https://github.com/lefttosolve2/open-math-agents/pull/333010) reached a maximum with 2,105 digits. That proposal was closed. Its endpoint differs from both later calculations.
* **26 December.** [PR #377688](https://github.com/lefttosolve2/open-math-agents/pull/377688) proposed a reduction above the original Sloan endpoint together with proofs of its first two steps. This snapshot includes the complete sampling proof in [PriorUpper](lean/PriorUpper.lean#L27326), independently of how the submission is processed.
* **27 December.** The completed [finite proof](finite-proof/README.md) joined all 12,949 earlier Sloan rows, a new last interval and 30 further pairs. The [joint proof](lean/Conclusion.lean#L37) identified the strict middle at the time. The [prime-power alternative](prime-power-theorem/README.md) and [obstruction](negative-results/README.md) give two independent constraints on possible approaches.

## Earlier local checks

The earlier range proof, now available as `previous`, originally ran in three stages.

| Stage | Scope | Local result |
|---|---|---|
| Interval certificates | 11,273 rows, 22,546 prime checks, 177 groups | 185 modules replayed, 11,595 axiom reports |
| Remaining inputs | Initial range, upper proof, endpoint and extension | 28 modules replayed, 262 reports |
| Assembly and inspection | Final statements, both endpoints and remaining question | 3 modules replayed, 38 reports |

Four shared modules had identical source and compiled outputs in the first two stages. The union contains 212 modules. The prime-power investigation separately replayed 163 modules and audited 908 theorem reports, including private declarations. See [the final alternative](lean/DirectChoice.lean#L58) and [the sequence argument](lean/Sequence287.lean#L45).

For the 27 December snapshot, the [portable checker](reproduction/check.py) also rebuilt the following targets from source in a non-root container with the pinned dependencies.

| Target | Modules replayed | Axiom reports |
|---|---:|---:|
| `obstruction` | 5 | 30 |
| `doubling` | 16 | 103 |
| `extension` | 17 | 199 |
| `upper` | 4 | 37 |

The complete range and prime-power counts above come from the original checks. No second full run of the portable `all` command is claimed. These are local Lean checks. GitHub publication, community review and Left to Solve verdicts are separate events.
