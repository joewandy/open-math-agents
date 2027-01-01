# G41 · The two ends of Sloan’s interval

[Research collection](../README.md) · [Rebuild instructions](REBUILD.md) · [Upper argument](g41/formal/analytic/Proof.md) · [Lean statement](g41/formal/analytic/G41Joint.lean)

**Erdős 287 remains open.** G41 excludes every sufficiently large maximum of a counterexample and extends the lower interval for [Sloan’s H2, receipt 164637](https://github.com/lefttosolve2/open-math-agents/blob/7ed44b038b450dc1f6c885f90ebb24a9862f4309/reductions/Erdos287.erdos_287.R1.H2.R3.H3.R2.H2.R1.lean). This snapshot preserves the original proof as of 1 January 2027. It uses the classical spectral argument and a prime distribution theorem proved using the upstream Dirichlet GRH development. Its Lean environment includes modules outside the [Left to Solve submission rules](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md).

## What changes for a possible counterexample?

Let $B$ denote the maximum. In the original problem the denominators are strictly increasing, exceed one and have reciprocal sum one. In H2 a set need only meet every adjacent pair in its interval and pass the specified prime tests. The full interval supplies the mass inequality. The selected set can have a different mass and can omit endpoints.

Use the following integers.

```math
b=\left\lfloor\frac{1053741\cdot2^{16970}}{10^6}\right\rfloor,\quad
Z=\left\lfloor\frac{27182818283\cdot10762645280393^{509}}{5000000000}\right\rfloor,\quad
C=2^{2^{10000\cdot4083\cdot(11\cdot2^{4079})^2}}.
```

| Maximum in H2 | Conclusion | Evidence |
|---|---|---|
| $b < B \le Z$ | Prime powers force a missing pair. The upper endpoint has 6,634 digits. | [Joined certificates](g41/formal/powers/G41PowerJoin.lean) |
| $Z < B < C$ | This is the remaining question, with the original interval and set conditions. | [Middle](g41/formal/analytic/G41Joint.lean) |
| $C \le B$ below the original upper endpoint | Two prime factors forbid adjacent sites far enough along the interval. | [Upper reduction](g41/formal/analytic/G41ClosedReadout.lean) |

For the list problem, the [ordered theorem](g41/formal/analytic/G41ClosedReadout.lean) works for every $B\ge C$, with no upper endpoint. The pair lies beyond the latest possible start because the reciprocal mass to its right is too small. The two omitted sites then force a gap of at least three. The [joint equivalence](g41/formal/analytic/G41BothEnds.lean) concerns H2. No inference that every H2 witness has reciprocal sum one is required.

## What was checked?

| Recorded check | Scope |
|---|---|
| [Upper replay](evidence/checked.log) | 617 local modules, 155 additional upstream modules and [38 target declarations](g41/formal/analytic/targets.txt) |
| [Lower replay](evidence/windows35.txt) | All 3,850 rows from 241 inputs, with 965 builds and 965 kernel replays |
| [Joint replay](replay/README.md) | All [33 named targets](g41/formal/analytic/joint-targets.txt) passed together in a fresh Lean 4.35.0 kernel. [Full log](evidence/joint.log) · [Input checks and results](replay/replay.txt) |

The joint check covers both endpoints, the equivalence with the remaining H2 interval, and the consequence for ordered lists. It used the pinned external library and the [repaired driver](replay/README.md#what-changed-for-this-replay). The run restored missing module files and used a symbolic expansion of the cutoff in a temporary proof body. The theorem statements are unchanged. The middle interval remains open.

The producer seals record digests of build artifacts. Rebuild those archives locally with [the pinned scripts](REBUILD.md). The source distribution includes the receipts and omits compiled objects. The standalone upper and lower checks and the joint check have different targets. The exercise checks the Lean statements under their pinned definitions. A separate human review of the mathematics and its interpretation would be valuable.

## Attribution

Prepared by [@joewandy](https://github.com/joewandy) with OpenAI Codex. See the [collection credits](../CREDITS.md), [analytic adaptations](g41/formal/analytic/NOTICE), [H2 attribution](g41/formal/h2/NOTICE) and [prime-power attribution](g41/formal/powers/NOTICE). The reproduced declarations use the [pinned upstream proofs](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef), [Vasil Zakiev’s witnesses](https://github.com/wargoblin/erdos-287-lean/tree/a02956c8bd80b3b7afcbfef79ce04030e0b91c0d/Lean) and Sloan’s interval argument. The notices record the source development before public packaging. See [LICENSE](../LICENSE).
