# The G41 reservation argument

[Removal](Removal.md) gives an effective paper argument for the single-prime and transfer estimates on the same reserved sample. The argument here leaves the actual signed sum over pairs of products of four or more primes, $\mathrm{Off}(R)\le .680T$. The companion partition separately identifies the central region with budget $.325T$. Even a complete proof of this upper theorem would leave the region below the G41 cutoff in Sloan's H2.

## Formal boundary

The formal results are conditional. The code imports local G41 modules and the companion Circle, Bridge and [pair split](../method/PairSplit.lean) files. The runner stages the 93 local object files in [Modules.txt](Modules.txt) from the preserved Q69 cache, excludes the external Erdos287 build and GRH package from the module search path, and compiles the new files inside the project's verified container. It runs a dependency check of both final declarations.

* [ReserveQuadratic](ReserveQuadratic.lean) uses the reduction kernel of Dirichlet characters to exclude odd prime squares and the factor 16 from the conductor of a primitive quadratic character.
* [ReserveChoice](ReserveChoice.lean) takes the numerical exceptional-zero alternative in `Conductor` and the effective filtered estimate (3) in `Distribution`. It picks one prime larger than $k^2$ when an exception is present, filters to the right moduli, and checks the range of every transformed endpoint. The choice when no exception exists is 1.
* [ReserveDivisors](ReserveDivisors.lean) proves the divisor moment with totient denominator by induction using Dirichlet convolution.
* [ReserveEndpoints](ReserveEndpoints.lean) caps the actual complete-modulus discrepancy, accounts for all higher powers, applies Cauchy on the filtered moduli, and supplies G41's `Main.Single` for the chosen sample.
* [ReserveLoss](ReserveLoss.lean) proves a Cauchy bound for the same signed kernel used by the group score, grouping all labels at each node.
* [ReserveGroups](ReserveGroups.lean) proves the disjoint-label correction for the reserved prime. It also ties the filtered proof to the G41 gap and H2 reduction. The direct entry points `gapFromGroups` and `h2FromGroups` need one sample with its two families of endpoint means and `Grouped.Works`. The entry points `conditionalGap` and `conditionalH2` use `Conditions`, consisting of a conductor with the stated analytic estimates and `Pairs.Arithmetic` plus `Pairs.Target` for every admissible large prime factor or the single unreserved choice. Those assumptions include Transfer, the bounds of .354 and .001 times the rate for the two selected regions, and the .325 times rate bound for the central region. The [pair split](../method/PairSplit.lean) recombines them by exact arithmetic.
* [ReserveAudit](ReserveAudit.lean) walks the dependencies of the latter two proofs, rejecting unrestricted BV, loaded and spectral routes and any axioms beyond Lean's usual three foundations. This diagnostic uses imported objects. The expensive fresh kernel replay of all imported dependencies is a separate check.

The general analytic number theory results in the paper, the transfer estimates, the rational integral computation and the signed target are outside this Lean derivation. Neither the paper nor the formal reductions establish the full upper theorem.

## Reproduction

The following historical check requires the original object cache. For a rebuild from the distributed sources use [the source checks](../Checks.md).

Run from this directory. Supply the preserved source root, the pinned Lean directory, the folder containing pin.Q69, and the companion proof directory with Circle.lean and Bridge.lean. The runner checks the cache hash and stages all temporary Lean build files inside the read-only sandbox's temporary filesystem. It compiles [Mark](../method/Mark.lean) separately. The temporary copies use the Lean 4.35 spellings for three conditional lemmas and two Mathlib imports. The independent [source build](../method/source.sh) targets 4.33.1 and adapts the spelling of the product inequality in ReserveQuadratic.

```sh
bash check.sh "$ORIGINAL" "$PINNED_LEAN" "$CACHE_DIR" "$SCORE_PROOF"
bash "$ORIGINAL/g27/box.sh" bash -c 'ulimit -v 180000; python -IB -' < IntegralCheck.py
```

[IntegralCheck.py](IntegralCheck.py) is independent of the earlier quadrature. It uses only the Python standard library and exact rational arithmetic. The [result](integral.log) is a separate computational check. Keep Python assertions enabled.

## Validation

The [pinned 4.35.0 check](check.log) compiled all eleven new and companion modules with warnings treated as errors. The audit found 4,629 imported modules, with no Erdos287 or G41Loaded. It traversed 45,673 constants for the conditional gap and 45,784 for the conditional H2 equivalence. Only propositional extensionality, classical choice and quotient soundness occurred as axioms. Both proofs use the new conductor bound, filtered mean conversion and pair partition. The check used the pinned G41 object files and did not replay the full dependency graph in a second kernel.

The two constants computed by [the rational check](integral.log) are at most 2.4900947553 and 1.8744461207. This numerical validation and the declaration audit leave the analytic assumptions visible.
