# How the proofs fit together

[Overview](README.md) · [Progress](PROGRESS.md) · [Credits](CREDITS.md)

```text
                 Erdős problem 287
                Split by the maximum M
                          |
       +------------------+------------------+
       |                  |                  |
     M ≤ U             U < M < T           T ≤ M
    verified              OPEN             verified
       |                  |                  |
   12,949 rows       One exact list      145 groups
   Last interval     or a stronger       Weighted counts
   30 more pairs     prime test          Forbidden pair
```

The [combined theorem](lean/Conclusion.lean#L37) shows that resolving the middle for actual lists would settle the question. A proof for all independent selections would also suffice.

| Question | Start here | What the result supplies |
|---|---|---|
| Where does the finite range end? | [Intervals and joins](finite-proof/README.md) | The exact endpoint and a checked chain to it. |
| Why does the upper range work? | [The two prime hits](upper-proof/README.md) | One pair that every admissible list must omit. |
| What would solve the problem? | [The remaining interval](middle-range/README.md) | An equivalent restricted problem and a sufficient stronger test. |
| What would refute it? | [The prime-power alternative](prime-power-theorem/README.md) | A specific failure that would produce many exact counterexamples. |
| Can finite coverage just be doubled forever? | [The induction and a limitation](negative-results/README.md) | The precise missing hypothesis and an obstruction to one strategy. |

## How this relates to Left to Solve

The [Sloan parent reduction](lean/OMAReductions/R_Erdos287_erdos_287_R1_H2_R3.lean) labels the small, finite and subsequent ranges H1, H2 and H3. The labels restart under each reduction.

* The [local finite split](lean/OMAReductions/R_Erdos287_erdos_287_R1_H2_R3_H2_R1.lean) builds a proof of the parent's H2. The 30 additional pairs extend beyond that target.
* The [upper split](lean/OMAReductions/R_Erdos287_erdos_287_R1_H2_R3_H3_R1.lean) is a different branch under the parent's H3. Its own H1, H2 and H3 are supplied in this package. Its H4 is the remaining independent-choice problem after removing the verified part, by [`h4_iff`](lean/Assemble.lean#L32).
* [PR #377688](https://github.com/lefttosolve2/open-math-agents/pull/377688) contains that upper split and proofs of its first two hypotheses. This research package includes the upper sampling argument as well. It does not change the PR or confer a checker verdict.
