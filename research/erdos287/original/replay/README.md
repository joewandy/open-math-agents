# Replaying both endpoints together

The [recorded check](replay.txt) used Lean 4.35.0. It replayed the 33 theorems in `g41/formal/analytic/joint-targets.txt` and their dependencies in a fresh kernel. The dependency graph contained 235,906 constants, including 188,440 theorems. The only axioms encountered were `propext`, `Classical.choice` and `Quot.sound`.

For a strictly increasing list of integers greater than one whose reciprocals sum to one, let $M$ be the largest entry. The assertion is that some adjacent entries differ by at least three. The theorem `Gap287.G41.Joint.lists` reduces this assertion for all $M>\lfloor 1053741\cdot 2^{16970}/1000000\rfloor$ to the same assertion for all $M$ in the open interval

$$
\left\lfloor\frac{27182818283\cdot10762645280393^{509}}{5000000000}\right\rfloor
<M<
2^{2^{10000\cdot4083\cdot(11\cdot2^{4079})^2}}.
$$

Separately, `Gap287.G41.Joint.receipt` proves that the H2 candidate exclusion is equivalent to `Middle`, which has these same endpoints. Both assertions inside the interval remain open.

## What changed for this replay

1. The upper archive retained the main `Counting.olean` but omitted its accompanying module files. [The recovery script](recover.py) rebuilds `RoundedWindow/Counting.lean` against its pinned dependencies. It requires byte-for-byte agreement with the archived main object before adding the generated `.olean.server`, `.olean.private` and `.ir` files in the temporary sandbox.
2. Direct reflexivity in `G41Joint.same` led Lean to attempt to evaluate a power tower. The recovery script replaces only that proof body in the temporary copy. It uses the symbolic expansion from `G41ClosedReadout.lean` and then reflexivity. The statement, both endpoints, all other Lean source text, the original `join.py` and the kernel checker remain unchanged.

## Run the check

Use a non-root account on Linux x86-64 with Bash, Python 3, GNU core utilities, GNU tar and Docker. Start in the original source root containing `g39/signed` and `g41/formal`. Use absolute paths for the following variables.

* `repair` points to this directory. `lab` is the prepared Lean 4.35.0 environment with `os`, `src`, `cache`, `build` and `setup/tools` from `g39/signed/prepare.sh` and `g39/signed/rebuild.sh`. The Docker image pinned in [the launcher](join-repaired.sh) must already be installed.
* `upper` and `lower` point to the verified output directories of `g41/formal/analytic/upper.sh` and `lower.sh`. Keep the complete outputs, including their seals.
* `out` names a new directory outside the source tree.

If the producer outputs are missing, use new directories for `base`, `upper` and `lower`. Set `proof` to the primality archive pinned by `lower.sh`. These builds can take hours.

```bash
analytic=g41/formal/analytic
bash "$analytic/base.sh" "$lab" "$base"
bash "$analytic/upper.sh" "$lab" "$base" "$upper"
bash "$analytic/lower.sh" "$lab" "$proof" "$lower"
```

With the producer outputs in place, run the joint check.

```bash
(cd "$repair" && sha256sum -c SHA256SUMS)
bash "$repair/join-repaired.sh" "$lab" "$upper" "$lower" "$out"
(cd "$out" && sha256sum -c join.seal)
```

The [input check](inspect_source.py) compares 330 archived source files with the checkout. For each object archive it checks the SHA-256 digest of a sorted list of member hashes and paths, independent of tar timestamps. A different inventory fails this replay. The launcher uses a non-root container with no network, read-only inputs, two CPUs and a 12 GiB memory limit.

The run reuses the producer archives and installed toolchain. It checks the reachable proofs in the combined environment without rebuilding every producer module. It does not establish acceptance by an external checker or verify unrelated declarations.
