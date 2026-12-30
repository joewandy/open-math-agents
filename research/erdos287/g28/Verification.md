# Reproducing G28

[Results](README.md) · [Lean inputs](sources.tsv) · [Portable checker](check.py) · [Arithmetic checks](evidence.py)

The directory contains all the local dependencies of the G28 proof and its arithmetic checks. The three checks below serve different purposes. Use a Linux shell and Python 3.12 with assertions enabled. Run as an ordinary user. Python uses only the standard library.

## Check the inputs

Begin in the directory containing this file.

```bash
g28="$PWD"
sha256sum --quiet -c SHA256SUMS
python3 -IB check.py --sources-only
python3 -IB check.py --arithmetic-only
```

The first command after the assignment checks the delivered files against the manifest. The second checks 34 Lean hashes and the local import order. The third compares ten outputs byte for byte, including the generated Lean census. None of these commands invokes Lean.

## Replay the proof

Use Lean 4.33.1 and [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). An existing installation with those versions works. From its Lake project directory use the last command below. For a fresh environment, [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) pins the same versions as the earlier release. Install [Elan](https://github.com/leanprover/elan) and Git first, then keep the shell and `g28` variable from above.

```bash
work="$(mktemp -d)"
git clone --filter=blob:none --no-checkout \
  https://github.com/google-deepmind/formal-conjectures.git "$work/formal"
cd "$work/formal"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env lean --version
lake env python3 -IB "$g28/check.py"
```

The setup requires downloads. The G28 checker itself can run offline. It imports only Mathlib and included modules. It never imports the open problem statement. Leave the dependency revisions in the upstream manifest unchanged. Use a writable temporary directory. The checker processes one module at a time and starts from fresh files on every run. Expect the census to take several minutes, with no progress update between modules 25 and 26.

A successful run ends with `PASS G28: 34 modules replayed, 91 distinct axiom reports`. A missing import usually means an incomplete Mathlib cache or an incorrect Lake environment. A source mismatch, missing report, unsuccessful Lean command or interrupted run leaves the replay incomplete.

## Formal boundary

The [source list](sources.tsv) gives the replay order for 19 G28 modules and 15 earlier modules or checks. The two fresh-import audits and the earlier crossing proof include the axiom queries from the original verification run. The checker runs Lean with warnings treated as errors, calls `leanchecker -v` on each local module and compares named axiom reports with the reports after fresh import. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The 91 reports count distinct named declarations queried. The examples in the audit are separate type checks. The toolchain and Mathlib are trusted inputs.

| Checked in Lean | What is still separate |
|---|---|
| [Mass](proof/G28Mass.lean), [charging a fixed subset](proof/G28Pinned.lean) and [ordered gaps](proof/G28Gap.lean) | The asymptotic upper constructions and all analytic estimates |
| [Reflection of the bitset test](proof/G28Reflect.lean), [forward and reverse implications](proof/G28Rows.lean) and [actual joint examples](proof/G28Examples.lean) | The converse gives an exact set with first term 2 and the specified bits. Coverage elsewhere remains unconstrained. |
| [Finite count](proof/G28Count.lean), [128 kernel blocks](proof/G28Census.lean) and [distinct maxima](proof/G28Multiplicity.lean) | The detailed six-way classification and counts in the two test intervals are also available as separate computations. The census checks the qualifying total and number of bases. |
| [Bounds on every base](proof/G28Min.lean), [synchronization](proof/G28Sync.lean), [sharp factor](proof/G28Spacing.lean) and [locations](proof/G28Location.lean) | [scales.py](a/scales.py) relates the decimal multiplier in the location theorem to the least common multiple through 320. The historical comparison windows come from G27. |
| [Higher digits](proof/G28High.lean), [grid seeds](proof/G28Seed.lean), [first terms](proof/G28Start.lean) and [incompatible demands](proof/G28Boundary.lean) | `Tail` is an explicit hypothesis for late exact attainment. Separate local masks and joint impossibility are formal. Preserving both endpoints and the two outside neighbours in the positive constructions uses [Return](d/Return.md). |
| [Counting losses in a correction](proof/G28Repair.lean) | The corrected path, jump bounds, positive reserve and its ability to realize grid values are hypotheses of the finite implication. |

The [fresh audit](proof/G28Audit.lean) includes explicit sets and sums, converts right-end charging to the count of starts, checks an ordered list, the empty band, low subsets, the two sharp starts with the conditional direction visible, the incompatible boundary demands and the cost at first denominator 2. The final run checks **11 examples, 91 matching axiom reports and 34 kernel replays**, counting the earlier imports once.

## Exact calculations

* [Survey](a/survey.py) uses modular inverses, rotating bitsets and the G27 prime test. [Dual](a/dual.py) sieves independently, clears by least common multiples and uses the opposite rotation. Both compute for every eligible $(K,p)$ the full low trace, the separate nonempty high-row flag and the best possible first index. The [nine digests and distributions](a/survey.jsonl) agree. [Scales](a/scales.py) also enumerates the two example masks by disjoint halves, checks their alternatives and brackets the exponents by integer powers. [Generate](a/generate.py) reproduces the census source byte for byte. No count beyond 65536 is inferred from this survey.
* [Propagation](b/Propagation.md) compares orientations and a direct static solver, including their agreement at surviving fixed points. [Supply](c/Supply.md) includes the two orientations of a composite contact and all 128 simultaneous choices from the G8 obstruction. The [boundary test](d/challenge.py) repeats exact interval comparisons and the modular tests at fixed endpoints.
* [Finite identities](d/finite.py) check every subset of the 11 possible zero sites before 16 on $[5,16]$. The 3,505 signed constructions and 47,104 signed minima include all allowed signs and all 23 tested offsets. They also check the harmonic identity on 131,070 words through maximum 18, of which 10 have mass one, and 523 grid seeds including 441 individual digit changes. On 78 choices of maximum and retained rows through 16, the path computation agrees with direct enumeration of 388,796 word instances. These exercise identities and the finite optimization. They do not test an asymptotic estimate at small size.
* [The rational audit](d/audit.py) recomputes inequalities using interval bounds for exponentials and integer or rational arithmetic. This checks numerical margins. Positivity of a Fourier coefficient sum, existence over all scales and the analytic number theory require the written arguments.
* The [threshold calculation](background/threshold/pairs.py) checks terminal rows and rational margins in the [pair lemma](background/threshold/pairs.md). Its [expected output](background/threshold/pairs.txt) is included.

## Reading the analytic checks

The main explicit range takes $L=\log N\ge4800,\ \ell=\log L$. At the lower endpoint use $8.47<\ell<8.48$. Bounds on powers and logarithms throughout the range follow by monotonicity. In particular $\ell^b/L^a$ decreases when $a\ell>b$, and $L^a\ell^b\exp(-dL)$ decreases when $a+b/\ell<dL$ for nonnegative powers. These inequalities hold at 4800 for the error comparisons used here and persist. The bounds on the rectangle dimensions and power blocks use the [G23 estimates](background/defect/rows.md#dimensions). In [Return](d/Return.md), $H\le L^6$, $L-6\ell-5>.988L$, and the pin count is less than a thirty-second of the rectangle. The initial mass is largest at the upper span endpoint. The full-tail margin remains positive down to $h=1.02$ for the endpoint application.

In [Repair](Repair.md), the high-frequency saving uses $10^9/(12\cdot64\cdot64^2)>10$. The grid size and free-strip bounds use the two ends of the indicated prime interval separately. For the reciprocal-prime integral, the endpoints contribute at most $5/(2L^2)$ and the integral error is at most $1/(2L)+3/(4L^2)$. At $\lceil N/100\rceil$ rounding changes $\log100$ by at most $100/N$, within the displayed margin. In [Reach](Reach.md), use $L=\log X>11730$ and $H_+\le(L+1)^6$. In each upper fraction the logarithmic derivative contributions to the numerator, multiplied by $L$, are at most $1+6/\log(L+1)$, less than the numerator itself. Exponential errors decrease as above. A bound on a complete doubling interval gives no such bound for an arbitrary shorter interval.

The leading orders in [Optimal](Optimal.md), [Fixed](Fixed.md) and [Parity](Parity.md) are asymptotic. The explicit inequalities are separately labelled. The G23 ten-layer estimate enters the positive first correction. The sharper refinements in [Refinements](Refinements.md) use the G23 threshold argument or Sloan's lower bound as specified there. These are paper inputs, with no claim here that an ineffective onset lies inside either remaining interval.
