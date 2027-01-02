# An alternative G41 upper argument for Erdős 287

**The new proof is incomplete.** The two old routes through spectral theory and the generalized Riemann hypothesis (GRH) are absent from the conditional Lean argument here. There is a paper argument for the reserved-prime estimates. A signed sum over pairs of actual values still needs a bound. Even after that bound is proved, the analytic arguments will need formal proofs. No submission has been made.

The original result remains available at the [pre-change recovery tag](https://github.com/joewandy/open-math-agents/tree/erdos287-g41-original-20270101/research/erdos287/original). It uses the external proof library. The [source archive](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-g41-original-20270101/research/erdos287/Erdos287-source.zip) is preserved separately from these changes.

[The joint replay](../../original/replay/README.md) verified all 33 selected declarations of the original argument after repairing the temporary build. It retains the external dependencies.

## Where the proof stands

Let $k=11\cdot2^{4079}$ and $C=2^{2^{10000\cdot4083\,k^2}}$. The aim is to show that at every maximum $M\ge C$, two consecutive integers above $29970M/80001$ and at most $M$ are absent from every exact sum of distinct unit fractions through $M$. The harmonic bound then forces a gap of at least three in any list ending at $M$. The adaptation to Sloan's H2 uses the exact definition in [receipt 164637](https://github.com/lefttosolve2/open-math-agents/blob/7ed44b038b450dc1f6c885f90ebb24a9862f4309/reductions/Erdos287.erdos_287.R1.H2.R3.H3.R2.H2.R1.lean). Its sufficient sampling grid is defined in [Bridge](score/Bridge.lean). This alternative concerns only the upper cutoff. It does not address the interval below it.

The [score](score/Rule.md) gives one to each prime and a smaller contribution to certain products of two or three primes. A short divisor sum reproduces the score through three factors. On the remaining inputs the residual is denoted by $R$. A sum over distinct labels uses signs determined by the two groups. Cancellation there could rule out clustering all the prime hits in three consecutive groups.

The [reserved-prime argument](reserve/Removal.md) allows a single possible exceptional character. Choose a prime dividing its conductor before constructing the arithmetic sample and omit that prime from specified sieves. This keeps the same sample for the ordinary prime count and both composite scores. The ordinary multiplicative large sieve handles the products. [Lean](reserve/ReserveGroups.lean) checks the reduction from explicit hypotheses on the conductor, distribution in residue classes and the score moments. The effective estimates supplying those hypotheses are paper results requiring review.

## Separating the pairs

Let $T$ be the predicted total prime mass, between 35 and 36 in this construction. All numbers below multiply $T$. The kernel is normalized before dividing by 16 in the final score. These are upper bounds on contributions to a signed sum. They do not measure a fraction of the proof completed.

| Disjoint cases for two nonzero residuals | Bound used in Lean | Evidence |
|---|---:|---|
| Both values have four factors and both largest primes are at least $X^{.462}$ | 0.354 | [Paper argument](correlation/Paired.md) and [directed arithmetic](correlation/paired.log), giving 0.3535982349080167 as a numerical upper bound under its hypotheses |
| Either value has at least 140 factors | 0.001 | [Paper bound](correlation/OneLargeCount.md) below 0.0003 in absolute value |
| Each value has 4 through 139 factors, excluding the first row | 0.325 | **Required, unproved** |
| Total sufficient for the upper argument | 0.680 | [Lean identity and implication](method/PairSplit.lean) |

The second row includes every pair with at least 300 factors altogether. An independent [shorter counting proof](method/Many.md) covers that subset, with the [marking and summation steps](method/Mark.lean) verified in Lean. The two bounds overlap. The total uses only the second row.

The [exact expansion](method/PairKernel.lean) shows why the third row still includes products where only one side has four factors and a large prime. Research Workspace's [conditional bound calculation](method/bound.rw) checks the [declared arithmetic](method/Split.json). It assumes the central estimate.

## Checking and continuing

The [reproduction guide](Checks.md) and [reserved-prime guide](reserve/README.md) distinguish the clean builds from analytic and numerical evidence. In each build, the audit rejects use of the previous loaded single-prime theorem, the old spectral route and any axioms beyond the usual three. A clean import list is only one part of the goal.

For the unproved estimate keep the two factorizations at the **same argument**, so that $c_i T_i-c_j T_j=h_i-h_j$. The [continuous cutoff](correlation/SmoothLead.md) gives a possible route to a bound on the signed average. It replaces the sharp divisor cutoff by a real integral of products indexed by the prime factors. A bound for a single factor cannot be multiplied across the two labels without a new argument.

The planned next stage is conditional on resolving that estimate and making the entire upper argument independent of the old proof routes. Then the separate middle-interval reduction can be simplified and checked against the current Left to Solve receipt and its checker. The [original lower proof](../../original/README.md) and [original upper proof](../../original/g41/formal/analytic/Proof.md) remain separate from the conditional replacement.
