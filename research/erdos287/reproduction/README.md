# Reproducing the Lean results

[Overview](../README.md) · [Source inventory](sources.tsv) · [Checker](check.py) · [Recorded results](../PROGRESS.md)

The downloadable bundle contains the same Lean and Python sources as this directory. Generated Lean certificate modules are included as text. No private server, external witness generator, precompiled local proof or author account is needed.

## G41b · Conditional checks

Follow the [G41b instructions](../g41/G41b-reproduction.md) for the numerical records and the separate conditional Lean reduction. The five comparisons and the build check the alternative argument under its stated hypotheses. Its arithmetic gap remains open.

## Original G41 proof · 1 January 2027

Start with the [result](../original/README.md) and the [separate Lean 4.35.0 instructions](../original/REBUILD.md). This stage requires public witness files and pinned upstream sources. Its proof scripts check their digests. The original 500-source check below covers only the earlier collection.

## G30–G41 supplement · 31 December 2026

For the 31 December results start with [G41 reproduction](../g41/REPRODUCE.md). This covers the exact arithmetic, a pinned container for finite computations, and a [combined Lean checker](../g41/LEAN.md). The original `sources.tsv` applies to the 500 files in `lean/`. The new checker has its own inventory digest, and `SHA256SUMS` covers the combined distribution.

## G26–G29 supplements

The four new directories can be checked independently of the original 500 modules. Obtain the archive or sparse checkout as in step 1. For an initial check, run the following from the extracted project root with Python 3.12 on Linux.

```bash
set -e
sha256sum --quiet -c SHA256SUMS
python3 -IB g26/check.py --arithmetic-only
python3 -IB g27/check.py --sources-only
python3 -IB g28/check.py --arithmetic-only
python3 -IB g29/check.py --controls-only
python3 -IB reproduction/ranges.py
```

Next follow step 2 to obtain the exact Lean and Mathlib versions. From the pinned Formal Conjectures directory, with `project` still pointing to the project root, run the commands below sequentially.

```bash
set -e
for part in g26 g27 g28 g29; do
  lake env python3 -IB "$project/$part/check.py"
done
```

Each checker uses a new working directory. The Lean replays cover the formal statements only. [G26](../g26/README.md) and [G29](../g29/README.md) repeat their numerical checks in the full run, while the ten [G28](../g28/README.md) calculations use the explicit arithmetic command above. The [range comparison](ranges.py) only checks integer arithmetic. It does not replay anyone else's proof.


## One-file check of the finite extension

To check just the final 24 intervals, use [the small ZIP](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-g41b/research/erdos287/day27/Erdos287-Day27.zip) and follow its [instructions](../day27/README.md). The proof needs only the pinned Lean and Mathlib versions. Its optional comparison with Sloan's H2 uses four upstream reductions. The supplement has its own [checksums](../day27/SHA256SUMS). The steps below cover the 500 modules in `lean/`.

## 1. Obtain just this project

[Download the ZIP](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-g41b/research/erdos287/Erdos287-source.zip), extract it and enter the `erdos287` directory. Alternatively use a sparse checkout.

```bash
git clone --depth 1 --filter=blob:none --sparse --single-branch \
  --branch erdos287-g41b https://github.com/joewandy/open-math-agents.git
cd open-math-agents
git sparse-checkout set research/erdos287
cd research/erdos287
```

The next command uses only Python 3.10 or later. It verifies all 500 source hashes, checks local imports and rejects dependency cycles. This is an integrity check. The mathematics is checked in step 3.

```bash
python3 reproduction/check.py --sources-only
sha256sum --quiet -c SHA256SUMS
```

The checksum list covers the individual files inside the archive, excluding the list itself. To reproduce the independent arithmetic checks, use Python 3.12 on Linux as an ordinary user with assertions enabled. No third-party Python packages are required. Run this from the project directory.

```bash
python3 -IB reproduction/evidence.py
```

The [script](evidence.py) checks the G24 band, shared factors and cuts. It also regenerates the two G25 rows and the 354-term list before independently checking the evidence. It compares six outputs byte for byte. These calculations supplement the Lean replays.

## 2. Set up Lean in a separate directory

Use a Linux shell with Python, Git, [Elan](https://github.com/leanprover/elan) and enough space for Mathlib. The pinned [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) checkout supplies the correct Lake environment. Its Lean toolchain is `leanprover/lean4:v4.33.1` and its Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following from the extracted project or sparse checkout. Keep this shell open through step 3.

```bash
project="$PWD"
work="$(mktemp -d)"
git clone --filter=blob:none --no-checkout \
  https://github.com/google-deepmind/formal-conjectures.git "$work/formal"
cd "$work/formal"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build FormalConjectures/ErdosProblems/287.lean
lake env lean --version
```

Leave the dependency revisions in the upstream manifest unchanged. For a preconfigured installation, set `project` to the absolute path of the extracted project and run step 3 from that same pinned Formal Conjectures checkout.

## 3. Choose a check

Start with the five-module obstruction proof. Use `ranges` for the main joined theorem, `second-digit` for the three separate intervals, or `separate` for the distant-row comparison.

```bash
lake env python3 "$project/reproduction/check.py" obstruction
```

For all 500 modules, including all numerical certificates, run

```bash
lake env python3 "$project/reproduction/check.py" all --jobs 2
```

Each invocation compiles the selected sources in a fresh temporary directory, runs `leanchecker -v` on each resulting module and audits the embedded `#print axioms` reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The checked range statement is restated in [Recheck.lean](../lean/Recheck.lean). Expect substantial CPU time for the full replay. Each invocation starts over. Use one job on a machine with limited memory. Set `TMPDIR` to a directory with room for temporary Lean objects.

| Target | Modules | Scope |
|---|---:|---|
| `obstruction` | 5 | Obstruction to a fixed list of multipliers and exponents |
| `doubling` | 16 | Conditional induction |
| `prime-powers` | 158 | Dependencies of `DirectChoice.either` |
| `upper` | 4 | Combined upper proof and three reduction files |
| `extension` | 17 | The additional 30 intervals |
| `previous` | 212 | Earlier finite and upper proof through the 4,067-digit cutoff |
| `grid` | 6 | Independent-choice criterion |
| `joint` | 15 | Simultaneous restrictions and linear relaxation |
| `second-digit` | 6 | Three additional intervals using binary divisibility |
| `day27` | 271 | Sloan's day 27 data and the joined 5,109-digit range |
| `continuous` | 277 | Continuous range through the 5,118-digit cutoff |
| `contacts` | 13 | Shared-factor restriction |
| `isolated` | 26 | Four-prime interval with 5,265-digit endpoints |
| `cuts` | 12 | Four-prime and five-prime endpoint tests |
| `ranges` | 290 | Joined range proof with two remaining open intervals |
| `separate` | 13 | Distant rows and the extra prime with 47 multiples |
| `all` | 500 | Every source, including five additional modules from the original 163-module prime-power check |

Modules overlap between targets. Do not add the counts. The original prime-power check also audited a separate import of all public and private theorem declarations. The portable checker audits the reports present in the released files. The two report counts serve different purposes.

## Reading failures

A hash error means a source differs from the snapshot. A missing import usually means the Formal Conjectures module has not been built or the command ran outside `lake env`. An interrupted run does not establish a theorem. The script exits on a compilation error, missing axiom report, unexpected axiom or kernel replay failure. A successful run ends in `PASS` with the requested target name.
