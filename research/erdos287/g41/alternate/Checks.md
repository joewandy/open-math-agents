# Checks and failed attempts

## Rebuilding the alternative argument

Start at the root of this collection after [preparing the G41b environment](../G41b-reproduction.md). Run the following command.

```sh
bash g41/alternate/method/source.sh
```

This checks the fingerprints in [Base.txt](method/Base.txt), builds those 93 source files and the 11 companion files in a fresh temporary directory and checks the declaration dependencies of both conditional theorems. The runtime supplies Lean 4.33.1 and its Mathlib dependencies. [The check](method/source-check.txt) found 4,397 imported modules and traced 45,330 and 45,423 constants respectively. No external Erdős 287 library was supplied to this run. The only compatibility edit to the 11 files for this toolchain is the name of the product inequality in ReserveQuadratic.lean.

For a second build use the corresponding pinned Lean 4.35.0 installation described in the [recovery archive](https://github.com/joewandy/open-math-agents/tree/erdos287-g41-original-20270101/research/erdos287/original). Supply its absolute root directory.

```sh
bash g41/alternate/method/source35.sh "$LEAN_435_ROOT"
```

The [second clean check](method/source35-check.txt) applied the original compatibility conversion to the base sources and rebuilt all 104 files. Only the new build directory and the Mathlib package paths were on the Lean search path in addition to the standard library. The audit found 4,629 imported modules and traced 45,682 and 45,793 constants. Both builds reported only classical choice, propositional extensionality and quotient soundness.

The [optional cached run](reserve/README.md) is a different check. Its base inputs are 93 named compiled modules from an earlier Lean 4.35 archive. The [audit](reserve/ReserveAudit.lean) inspects the imported modules, the constants used by both final results and their axioms. The ordinary checks here are distinct from a fresh kernel replay of all dependencies. The two final results explicitly require the analytic premises described in [the guide](README.md). An axiom report cannot discharge those premises.

The [paired calculation](correlation/Paired.md), [earlier four-factor calculation](correlation/LargeFour.md) and [independent moment integration](reserve/Removal.md) give their numerical checks alongside the arguments. For example, from the checkout root

```sh
bash g41/wide.sh - 50000 12 < g41/alternate/correlation/paired.py
bash g27/box.sh python -IB - < g41/alternate/reserve/IntegralCheck.py
```

The two calculations have different purposes. Neither estimates the signed correlation on the central pairs.

## What failed

* The earlier elementary discrepancy theorem in G21 has a verified range up to exponent .0048 for its auxiliary modulus. The G41 weight allows .025. No valid substitution of that theorem at the G41 parameters was found.
* A trial with small integer partitions allowed the nonnegative score to differ from the short divisor sum only at selected factor counts. The example at 25 units gave a cost above 1 with only four factors released. The larger relaxations allowed large corrections, and the solver used floating-point arithmetic. No inequality here relies on any of these model results. The pilot and outputs are preserved with the private research exhibits.
* The first marking proof needed the finite sum multiplication import, compatible successor forms and a higher local exponentiation threshold. The signed kernel expansion required rewriting division as multiplication by an inverse. Two preliminary builds exposed ambiguous names for the rate and group functions once the complete sample modules were imported. The sources now qualify both names. A malformed axiom name in the audit was corrected. The final check rebuilt all inputs after the fixes.
* The separate baseline check needed the companion files of one imported module and a symbolic proof for an equality of huge cutoffs. The recovery code rebuilds that module, compares the original compiled bytes and replaces the proof body of the equality without changing the statement. The baseline continues to use the original external inputs.
