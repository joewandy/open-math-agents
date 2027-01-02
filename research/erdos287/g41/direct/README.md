# Direct prime separation for G41

**Prime separation on the actual integers remains open.** The new conditional paper estimate improves the within-group prime second moment per hit from 14.475 to 14.17254. A bound strictly below 11.851648 would force the two prime groups needed for the large-maximum case of Erdős 287. The remaining question can be restricted to simultaneous composite products of two or three primes each.

## What would finish this route

Use the same weighted progression and eleven groups as [G41](../Theorem.md). Every hit is a prime value of a label at the sampled integer. Two hits in groups differing by 3 through 8 at the same integer imply the required adjacent omissions. They force a gap in every admissible exact list at this maximum. The conditional result applies at the original G41 cutoff and leaves the lower range of Sloan's H2 separate.

| Quantity | Bound from the paper inputs | Sufficient bound |
|---|---:|---:|
| Within-group prime second moment divided by all prime hits | At most 14.17254 | Below 11.851648 with projection |
| Occupied groups divided by all prime hits | At least .0706069 | .086 for the stronger payment test |
| Net signed remainder on 4 through 106 factors after removing the four-factor edge | At most 5.427375 | At most 2.43062 with projection |

The first two rows come from the same estimate. The third translates it back to [the earlier switch](../bias/Switch.md) after subtracting the original composite contribution. None of these upper or lower estimates measures an observed shortfall.

[The new signed score](Coupled.md) retains the positive contribution from composite partners. With $F$ its score on two- and three-factor products, the following are **alternative sufficient conditions** under the stated inputs.

* Among labels weighted by $F$, the same group at the same integer has at least .952 prime hits on average.
* For distinct scored labels in the same group, their weighted sum of products over ordered pairs is at most $1.078$ times the square of the total weighted score divided by eleven. [The derivation](Pairs.md) includes the full diagonal bound and the slightly looser test for all lengths.
* Without projection, a weighted average shortage below six score units per group of at most .908 suffices. The exact penalty for integer prime counts gives a sharper version.

The first two tests use the [projection bounds](projection/README.md). These follow on paper from the filtered single-prime estimates with the same reserved prime. No independence of labels, spectral theory or generalized Riemann hypothesis is assumed in the arithmetic route. The analytic transfers need independent review and formalization. The simultaneous product inequality remains unproved.

## Why the remaining estimate matters

[The four-factor analysis](four/README.md) shows that one direct square estimate already costs more than the available allowance. This is a limit of the estimate. [The continuous comparison](model/README.md) satisfies all 150 whole-bin tests with less than a quarter of the stated sieve allowances, yet confines every prime to three consecutive groups. It does not reproduce all the integer relations. It differs from [the earlier comparison](../bias/Separation.md), which fails the .042 test while having enough occupied groups.

The next useful calculation is a joint upper estimate for the two products in [Pairs](Pairs.md) that keeps their exact affine difference, residue class and short weight. The single-label distribution and whole-bin tests do not by themselves supply it. No impossibility result for the original integers follows.

## Evidence

* [Search and negative results](Search.md) distinguishes exploratory fits and Research Workspace calls from proofs.
* [Formal results](formal/README.md) cover the switched identity, exact occupancy correction, sharpened thresholds, composite criteria and conditional return to gaps. The focused [Lean output](formal/checked.txt) has 39 modules, 68 axiom reports for the new declarations and 33 dependency audits.
* [Replay script](checks/check.sh) and [comparison log](checks/replayed.txt) cover the directed arithmetic, independent numerical check, search, models and Lean implications in pinned workers. They leave the finished [original replay](../../original/replay/README.md) unchanged.
