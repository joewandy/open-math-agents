# Progress and verification record

**Snapshot of 27 December 2026.** The original conjecture remains open. This release publishes source code for partial results and a reproducible restriction of the question to the interval in the [roadmap](ROADMAP.md).

## What changed

* **21 December.** The earlier [finite proof in PR #333010](https://github.com/lefttosolve2/open-math-agents/pull/333010) reached a maximum with 2,105 digits. That proposal was closed. Its endpoint differs from the one in this release.
* **26 December.** [PR #377688](https://github.com/lefttosolve2/open-math-agents/pull/377688) proposed a reduction above the original Sloan endpoint together with proofs of its first two steps. This snapshot includes the complete sampling proof in [PriorUpper](lean/PriorUpper.lean#L27326), independently of how the submission is processed.
* **27 December.** The completed [finite proof](finite-proof/README.md) joined all 12,949 earlier Sloan rows, a new last interval and 30 further pairs. The [joint proof](lean/Conclusion.lean#L37) now identifies the strict middle. The [prime-power alternative](prime-power-theorem/README.md) and [obstruction](negative-results/README.md) give two independent constraints on possible approaches.

## What was checked locally

Each released Lean file has the same SHA-256 digest as a source in a completed replay. The [manifest](reproduction/sources.tsv) lists each file once. The range proof originally ran in three stages.

| Stage | Scope | Local result |
|---|---|---|
| Interval certificates | 11,273 rows, 22,546 prime checks, 177 groups | 185 modules replayed, 11,595 axiom reports |
| Remaining inputs | Initial range, upper proof, endpoint and extension | 28 modules replayed, 262 reports |
| Assembly and inspection | Final statements, both endpoints and remaining question | 3 modules replayed, 38 reports |

Four shared modules had identical source and compiled outputs in the first two stages. The union contains 212 modules. The prime-power investigation separately replayed 163 modules and audited 908 theorem reports, including private declarations. See [the final alternative](lean/DirectChoice.lean#L58) and [the sequence argument](lean/Sequence287.lean#L45).

For this public snapshot, the [portable checker](reproduction/check.py) also rebuilt the following targets from source in a non-root container with the pinned dependencies.

| Target | Modules replayed | Axiom reports |
|---|---:|---:|
| `obstruction` | 5 | 30 |
| `doubling` | 16 | 103 |
| `extension` | 17 | 199 |
| `upper` | 4 | 37 |

The complete range and prime-power counts above come from the original checks. No second full run of the portable `all` command is claimed. These are local Lean checks. GitHub publication, community review and Left to Solve verdicts are separate events.

## Scope

The research branch contains no claim that an arbitrary doubling succeeds, that the necessary prime-power pair always occurs, or that any counterexample exists. Work in progress, conjectural improvements to the threshold and unpublished trial calculations have been left out.
