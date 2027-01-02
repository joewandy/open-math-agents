# Deletion on the original G41 sample

[BiasDeletionSample.lean](BiasDeletionSample.lean) applies [the deletion test](DELETION.md) to the same point, label values and prime hits as [the payment proof](PAYMENT.md). The remaining deletion estimate is a hypothesis.

In each group the prime count is `C`. Each prime scores exactly one third. Let `H` be the weighted prime mass, let `t = H/11`, and let `Z` be the sum of the unmodified scores of the nonprime labels divided by `t`. The expectation `E` sums over all point and group pairs with the point weight divided by eleven.

Lean identifies `E[C] = t` and recovers the original sample mass. It proves `E[Z] = μ − 1/3` and `E[max(−Z,0)] ≤ N/H`, with `μ` the original normalized score and `N` the weighted sum of negative parts of individual scores. The excess in the deletion test equals the original occupied-group excess.

The numerical assumptions for `Sample.deletion_paid` are

* `3.187 ≤ H/11 ≤ 3.194` and sample mass at least `0.99999`
* `μ ≤ 0.999132` and `N/H ≤ 0.016108`
* `D = E[k(C)(Z−1)] ≤ 0.02745`.

The theorem gives strict payment above `0.086 H` and `Credit.Wins`. With sample mass at most `1.00001`, `Sample.deletion_forced` also gives strict payment above three times that mass and two occupied groups at a common point with index difference from three through eight. The imported payment module contains the separate quartic route. The deletion conclusions assume no bound on the quartic average.

From the research checkout run `bash g41/bias/formal/check-deletion-sample.sh` with the pinned runtime. [The verification log](deletion-sample-checked.txt) includes both theorem statements and their axiom reports. The first development check needed an explicit split on the occupied indicator and an explicit application of the original group constructor. Both fixes precede the clean build.
