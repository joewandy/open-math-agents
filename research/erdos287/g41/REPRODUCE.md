# Reproduce G41

> **1 January 2027 update.** The [original G41 Lean development](../original/README.md) includes the subsequent proofs of the upper estimates and the lower interval certificates. This page records the earlier stage of 31 December.

[Main result](README.md) · [Proof](Theorem.md) · [Corrections](Review.md) · [Lean instructions](LEAN.md)

Start in the extracted `erdos287` directory, or in `research/erdos287` in the repository. The [collection instructions](../reproduction/README.md) describe how to obtain it. The source archive excludes generated build products. The collection manifest covers its contents except the manifest itself.

## Check the files and the main numbers

On Linux with Python 3.12 and GNU coreutils, run

```bash
sha256sum --quiet -c SHA256SUMS
python3 -IB g41/bounds.py
python3 -IB g41/verify_lean.py --all --sources-only
```

[The small arithmetic check](bounds.py) uses only the Python standard library. It compares the exponents of the towers as integers, encloses both third logarithms using a series with a geometric bound on its remainder, and checks the reciprocal identities, location, rounded price and positive surplus. It also checks the numerical ceiling relevant to $a=434$. All decisions use fractions. The Lean source check validates the input inventory, theorem lists and import order without compiling anything.

## Replay the finite evidence

The [driver](verify.sh) expects a non-root Linux user with access to Docker, Linux containers, cgroup v2, and one CPU and 2 GiB available to the container. It uses the pinned Python image with a C++17 compiler. Fetch the image once if it is absent. The replay itself runs offline, checks the sandbox settings and mounts the sources read-only.

```bash
docker pull python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
bash g41/verify.sh
```

The main command runs all the G41 numerical checks. For the smaller checks only, use `bash g41/verify.sh --quick`. The script stops on an error or a difference from the recorded numerical text. It builds the level generator with undefined-behaviour checks, generates the trace in temporary storage and compares its digest before accepting each integration.

| Output | What to look for |
|---|---|
| [Scale](scale.txt) | The value of $T$ is above 35. The rounded price is 3.397638794. The lower surplus exceeds 0.0010195. |
| [Placement constraints](assign/algebra.txt) and [spectral exponents](spectral/exponents.txt) | The affine inequalities are checked under their given domains. The `control mismatch` row is the deliberate test of the old bound. |
| [Phase tests](checks/phases.txt) and [rotations](spectral/tuples.txt) | Small exhaustive controls, including failures when changing a sign, a divisor or an inverse. [The formal deductions](Additional.md) give broader coverage. |
| [Reversed coverage](reverse/verified.txt) | The interval calculation at level 0.569860. [The packing argument](reverse/Packing.md) explains the return to continuous ranges. |
| [First integration](assign/full.txt) | All 3,653,461 cells retained, 767 maximal placements, nine levels. Upper price 3.397637666525209848. |
| [Second integration](second/checked.txt) | Upper price 3.397152340928007806. The integration code is separate. The [signed table](assign/signed.json) and emitted levels are shared. |

The table is a fixed witness. Finding another table or rerunning the exploratory optimizer is unnecessary. The [proof](Theorem.md) uses the weaker rounded bound $3.397638794<3.398$. Neither integration certifies the analytic passage to primes.

## Reproduce the comparisons with earlier results

```bash
bash g41/verify.sh --context
```

This separate command compares 12 earlier outputs. It checks [G35 prices](../g35/price.txt) and [the previous scale](../g35/result.txt), six G39 outputs including [the fixed cases](../g39/assigned.txt) and [marked exponents](../g39/marks/envelope.txt), and four G40 outputs including [the start calculation](../g40/starts.txt) and [finite coverage examples](../g40/finitetest/checked.txt). This includes a longer enumeration of graph components. It does not repeat all exploratory calculations from earlier stages.

## Replay the proofs

Use the [Lean guide](LEAN.md) for the exact dependencies, commands and [recorded results](lean-results.txt). The combined checker builds the proof modules from source, replays each module in the kernel and checks the named axiom reports again after import. The [assumptions in `uniform`](lean/G41Main.lean#L70-L83) explain why even a successful run leaves the analytic part of the argument on paper.
