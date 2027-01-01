# What Lean checks in G41

> **1 January 2027 update.** The [original G41 Lean development](../original/README.md) includes the subsequent proofs of the upper estimates and the lower interval certificates. This page records the earlier stage of 31 December.

**Lean verifies a conditional gap theorem.** For a given maximum $N$, [`uniform`](lean/G41Main.lean#L70-L83) requires a finite sample with [the stated geometry](lean/G41Main.lean#L9-L18), nonnegative weights, $t\ge35$ and six inequalities on that same sample. It concludes [`G33.Safe N`](../g33/lean/G33Count.lean#L14-L18), meaning that every strictly increasing list of integers greater than one ending at $N$ with reciprocal sum one has two successive entries differing by at least three.

The [paper argument](Theorem.md) uses its stated analytic inputs to supply the sample and inequalities for every maximum at or above the proposed threshold. That construction, the analytic estimates, the numerical integrations and their application at the stated scale remain outside the Lean proof. The full conjecture remains open.

## Which file establishes what?

| File | Result and scope |
|---|---|
| [G41Score](lean/G41Score.lean) and [G41Main](lean/G41Main.lean) | `separated` forces two occupied groups at the same argument. `crossPair` then produces two consecutive omissions. `uniform` uses the [harmonic sum bound](../g33/lean/G33Count.lean#L43) to force a gap for any starting denominator. `rate` and `margin` verify scalar estimates separately. |
| [G41Family](family/G41Family.lean) | `ordered` constructs an exact list ending at $42\cdot30^r$ for every natural $r$. `newlyCovered` and `size` prove that 3,172 integer indices of the chosen family lie between the two cutoffs. `useThreshold` takes the gap theorem above the new cutoff as an explicit premise. |
| [G41Compare](compare/G41Compare.lean#L160-L174) | `fromMoments` proves $10000U+65N<10000T$ with the six inequalities, the geometry and additional hypotheses on the prime factors, rows, starting interval and maximum. |
| [G41Many](many/lean/G41Many.lean) and [G41Charge](many/lean/G41Charge.lean) | Conditional deductions about the surplus, repeated labels and missed pairs. The paper supplies the data and the resulting quantitative bound in terms of the maximum. |
| [G41Pack](lean/G41Pack.lean#L98-L107) | `completion` gives one shift that fits all remaining slots from a feasible prefix satisfying its bounds. The finite placement check supplies the prefixes. |
| [G41Projection](projection/G41Projection.lean) and [G41Bridge](bridge/G41Bridge.lean) | The [phase calculation](projection/README.md) on actual records and the [surviving identity](bridge/README.md) on the enlarged domain. The analytic cost of enlarging the sum remains a paper argument. |
| [G41Spacing](spacing/G41Spacing.lean) | [Finite spacing estimate](spacing/README.md) with explicit support and multiplicity assumptions. The [application](Additional.md) must account for all labels. |
| [G41Modular](trace/G41Modular.lean) | `traceCount` and `reducedCount` bound finite sets of modular representatives under the stated congruence and divisor hypotheses. `averageCount` and `uniformScale` control the sum over varying moduli and the endpoint errors. |
| [G41Trace](checks/G41Trace.lean) | Algebraic identities, exponent bounds and a smoothness estimate under explicit inequalities. The spectral estimates themselves remain analytic inputs. |

## Reproduce the checks

Start in the extracted `erdos287` directory with Python 3.10 or newer. The [checker](verify_lean.py) uses only the standard library. The quick check reads the entire Lean input inventory and checks the import order and theorem lists without invoking Lean.

```bash
erdos="$PWD"
python3 -IB g41/verify_lean.py --all --sources-only
```

With [Elan](https://github.com/leanprover/elan) and Git installed, use the following [pinned Lake environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). It supplies Lean 4.33.1 and [Mathlib at `0df444a`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The local proofs import only Mathlib and one another. Preparing the dependencies requires network access. An existing installation at the same pins can be reused.

```bash
work="$(mktemp -d)"
git clone --filter=blob:none --no-checkout \
  https://github.com/google-deepmind/formal-conjectures.git "$work/formal"
cd "$work/formal"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env lean --version
```

Choose one command in that environment. The second includes the first.

```bash
lake env python3 -IB "$erdos/g41/verify_lean.py"
lake env python3 -IB "$erdos/g41/verify_lean.py" --all
```

The checker verifies the Lean compiler version and a SHA-256 digest covering all 67 input paths and file contents. It builds byte-identical copies of the sources in an empty temporary directory, treats warnings as errors and invokes `leanchecker -v` on each local module. A fresh module imports the compiled proofs and repeats each named `#print axioms` request. The checker requires identical reports and allows only `propext`, `Classical.choice` and `Quot.sound`. It trusts the installed toolchain and Mathlib. The full run includes the earlier [Exclusion](../lean/Exclusion.lean) and [MassWindow](../lean/MassWindow.lean) modules. The separate G39 experiment with external spectral proof sources falls outside this collection.

## Replay record

The [recorded `--all` run](lean-results.txt) used an offline, non-root Linux container with one CPU, 6 GiB of memory and the prepared dependencies. The totals include each fresh import module in the replay count. Each reported theorem counts once, even when several stages depend on it.

| Scope | Local proof modules | Matching axiom reports | Kernel replays |
|---|---:|---:|---:|
| G41 with its prerequisites | 24 | 171 | 25 |
| Full `--all` run, including G41 | 67 | 343 | 69 |
