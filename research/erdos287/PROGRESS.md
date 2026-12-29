# Progress and verification record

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
