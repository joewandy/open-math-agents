# Can the excess score on occupied groups be at most 0.042?

**The bound remains open for the simultaneous integers.** The strongest upper bound obtained here is **0.275368**, conditional on the paper estimates for individual labels and weighted residue counts. A separate argument reduces 0.042 to a more restricted signed sum with an upper allowance of 0.0405. The size of that sum on the simultaneous integers is unknown.

There are eleven groups at each sampled integer. A group is occupied when one or more of its values is prime. The [score](../credit/Score.md) depends on the prime factors of each value. We need to bound the excess of score in the groups selected by the presence of a prime. The denominator $H$ counts **all** weighted prime hits. Each label obeys $c_i T_i(n)=D n+u+h_i$ with the **same** $n$.

## The most informative results

* [A bound for the whole sample](Proxy.md) uses a signed sum of divisibility indicators and [a sieve counting which labels survive](Survival.md). It improves the earlier [0.359523 bound](Upper.md). [A different argument](Tilt.md) gives 0.29628. [Lean](formal/PROXY.md) and [Research Workspace](rw/proxy.rw) check the numerical implication to 0.275368. All arithmetic distribution estimates remain external to that formal calculation.
* [A partition by the last composite](Pivot.md) identifies each group with no primes exactly once. If every value has a prime divisor through $X^{1/21}$ the contribution is below 0.001345. If some value survives, take the one whose least prime factor is largest. The contribution when it has nine or more factors is below 0.000992. The remaining estimate concerns **two through eight factors on this one label**. Every other label must have a smaller prime divisor. [Lean](formal/PIVOT.md) verifies the unique selection, the partition and the implication to 0.041987 if the remaining term is at most 0.0405. The three numerical inputs are hypotheses.
* [Comparison laws](Compatible.md) on lists of integers pass the short correlation tests, retain the original single-label distributions, share small residues and never share a prime factor across labels. [The new checks](ModelCheck.md) show that the aggregate proxy bounds and the two priced parts of the partition also hold. Nevertheless the remaining term is below 0.025 in one law and above 0.04379 in the other. Neither law uses a single argument for all the values. This is a limit on the inference from those bounds.
* [The difference between the score test and the goal](Separation.md) matters for G41. The law that exceeds 0.0433 for the total excess still pays more than 0.1353 per prime hit, well above the required 0.086. For separation, the signed estimate of [Switch §6](Switch.md) deserves priority over proving the stronger score test. It also remains open.

## Other tests on the same progression

| Question | Result | Scope |
|---|---|---|
| What does one label contribute? | Total mean per prime between .999131 and .999132, negative cost below .016108 | [One-label argument](Fixed.md) and [enclosed integrals](Marginal.md) |
| How large can the eligibility count fluctuate? | Relative mean squared error below .00004 for the prime rate estimated from this count | [Actual mask](Mask.md) |
| Can most of the score be expressed by short divisor sums? | The remaining positive charge for lengths up to 3 and from 107 onwards costs less than .00175. The selected short sum and lengths 4 through 106 remain | [Actual factorization](Switch.md) |
| Do the marginal distributions and short tests between replacement laws decide the answer? | Two such laws give below .017 and above .043 respectively | [Comparison laws](Comparison.md) |
| How many labels matter in a comparison with a product law? | Three-wise agreement allows above .05071. Four-wise agreement implies below .041847 | [Separate comparison](Order.md) |
| What information is lost by redrawing? | A residue test valid identically on the progression retains less than $10^{-1000}$ of its weighted mean under either law in Comparison | [Common argument](Residues.md) |

These estimates use the stated paper assumptions on the original scale, the ordinary estimates for a single label and its divisors, and a common reserved prime. They require review and formalization. The models are mathematical comparisons. No modeled value estimates the true excess here.

## Comparing the rest of a group

[The deletion test](Deletion.md) is the simplest remaining numerical condition. Remove a point-weighted prime hit and inspect the other labels in its group. Compare with deleting a uniformly chosen label from an ordinary weighted group. If the difference in mean test values is at most .00857, the target follows. Above .00983 the target fails. [Lean](formal/DELETION.md) proves the two underlying inequalities in terms of a weighted sum. The difference remains unknown on the full progression. [The sample proof](formal/DELETION-SAMPLE.md) also checks the conditional payment and separation without a quartic hypothesis.

[Keeping every partner intact](Partners.md) limits the effect of changing the reference choice to an eligible label to .000216. This leaves one centered average to bound by .00835, comparing prime hits with eligible labels. [The baseline calculation](Baseline.md) separately controls a prediction using the eligibility mask.

[A short-divisor comparison](Short.md) removes every fixed term supported on total product at most $X^{.474}$, even if it touches many other labels. [Stopping when that product first exceeds the cutoff](Crossing.md) gives a sufficient remaining signed estimate of .00834. This is a different quantity from the last-composite sum. [The arithmetic check](rw/crossing.rw) and [its control calculation](rw/unpriced.rw) distinguish the required estimate from what was proved.

## One sufficient arithmetic test

[The quartic](Quartic.md) gives a signed sum of eight pair, seven triple and five four-label contributions, evaluated at the same argument. An upper bound of .000205 on this sum of differences from explicit references would give an excess below .042 and hence at least .086 per prime hit. The 20 terms involve cancellation. The .000205 is a sufficient error budget, with no estimate of the actual error. [Lean](formal/README.md) verifies the pointwise inequality for arbitrary counts and scores and the weighted implication from two numerical hypotheses. The original joint average is outside that proof.

[Research Workspace](rw/combined.rw) checks the implication under [these explicit inputs](rw/combined.json). [The second calculation](rw/integer.rw) checks the two comparison bounds and what additional estimate would suffice to use them. [The search notes](Search.md) record the unsuccessful approaches and the corrected input.

## Reproduction and scope

Run the following in the extracted research directory with the pinned offline workers available.

    bash g41/bias/checks/check.sh

[The recorded pass](checks/replayed.txt) compares all seventeen arithmetic programs and the seven Lean verification records byte for byte, including [the sample and payment proof](formal/PAYMENT.md). The shell uses the read-only non-root launchers and does not dispatch research. The scripts verify the finite calculations. Neither the analytic transfer nor the joint arithmetic test has a Lean certificate here.

The [original joint check](../../original/replay/README.md) concerns the earlier G41 argument with the external library. It is independent of the new route. The middle interval and submission are outside this investigation.
