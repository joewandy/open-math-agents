# Reproducing the Lean results

[Overview](../README.md) · [Source inventory](sources.tsv) · [Checker](check.py) · [Recorded results](../PROGRESS.md)

The downloadable bundle contains the same Lean and Python sources as this directory. Generated Lean certificate modules are included as text. No private server, external witness generator, precompiled local proof or author account is needed.

## 1. Obtain just this project

[Download the ZIP](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-verified/research/erdos287/Erdos287-source.zip), extract it and enter the `erdos287` directory. Alternatively use a sparse checkout.

```bash
git clone --depth 1 --filter=blob:none --sparse --single-branch \
  --branch erdos287-verified https://github.com/joewandy/open-math-agents.git
cd open-math-agents
git sparse-checkout set research/erdos287
cd research/erdos287
```

The next command uses only Python 3.10 or later. It verifies all 386 source hashes, checks local imports and rejects dependency cycles. This is an integrity check. The mathematics is checked in step 3.

```bash
python3 reproduction/check.py --sources-only
```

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

Start with the five-module obstruction proof.

```bash
lake env python3 "$project/reproduction/check.py" obstruction
```

For all 386 modules, including all numerical certificates, run

```bash
lake env python3 "$project/reproduction/check.py" all --jobs 2
```

Each invocation compiles the selected sources in a fresh temporary directory, runs `leanchecker -v` on each resulting module and audits the embedded `#print axioms` reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The checked range statement is restated in [Inspect.lean](../lean/Inspect.lean). Expect substantial CPU time for the full replay. Each invocation starts over. Use one job on a machine with limited memory. Set `TMPDIR` to a directory with room for temporary Lean objects.

| Target | Modules | Scope |
|---|---:|---|
| `obstruction` | 5 | Obstruction to a fixed list of multipliers and exponents |
| `doubling` | 16 | Conditional induction |
| `prime-powers` | 158 | Dependencies of `DirectChoice.either` |
| `upper` | 4 | Combined upper proof and three reduction files |
| `extension` | 17 | The additional 30 intervals |
| `ranges` | 212 | Joined finite and upper proof, including the inspection |
| `all` | 386 | Every source, including five additional modules from the original 163-module prime-power check |

Modules overlap between targets. Do not add the counts. The original prime-power check also audited a separate import of all public and private theorem declarations. The portable checker audits the reports present in the released files. The two report counts serve different purposes.

## Reading failures

A hash error means a source differs from the snapshot. A missing import usually means the Formal Conjectures module has not been built or the command ran outside `lake env`. An interrupted run does not establish a theorem. The script exits on a compilation error, missing axiom report, unexpected axiom or kernel replay failure. A successful run ends in `PASS` with the requested target name.
