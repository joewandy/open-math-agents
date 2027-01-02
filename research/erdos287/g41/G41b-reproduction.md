# Reproduce the G41b checks

[Research question and results](G41b.md) · [Joint argument](joint/README.md) · [Lean assumptions](joint/formal/README.md)

This branch contains the paused alternative upper argument. Its latest Lean theorem derives a gap from explicit hypotheses. The two proposed lower bounds on the composite scores and the required analytic estimates remain open. The [separate G41 replay](../original/replay/README.md) retains its external dependencies.

## Check the sources

Use either [the branch archive](https://raw.githubusercontent.com/joewandy/open-math-agents/erdos287-g41b/research/erdos287/Erdos287-source.zip) or a checkout of `erdos287-g41b`. Start in the extracted `erdos287` directory or in `research/erdos287`. Keep these commands in one Bash session. The checks use a non-root account on Linux x86-64, GNU tools, Git, Elan and Docker with cgroup v2. Allow at least 8 GiB for a proof worker plus host headroom. Network access is needed on the host to obtain dependencies. The workers run offline with read-only sources.

```bash
set -euo pipefail
erdos=$(pwd -P)
test "$(id -u)" -gt 0
sha256sum --strict --check --quiet SHA256SUMS
sha256sum --strict --check --quiet g41/alternate/method/Base.txt
image=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
docker image inspect "$image" >/dev/null 2>&1 || docker pull "$image"
unset G41B_PYTHON_IMAGE
```

## Check the five numerical records

The latest exact checks use only the Python standard library. To compare their outputs with the distributed records, run

```bash
for file in tests/geometry tests/sign tests/model shift/check profiles/check; do
  out="$file"
  if [[ "$file" == profiles/check ]]; then out=profiles/checked; fi
  bash g41/wide.sh - <"g41/joint/$file.py" | cmp - "g41/joint/$out.txt"
  echo "Matched $out.txt"
done
```

These comparisons cover the matrix and frequency bounds, the signed comparison, the confined model, the directional sieve certificates and the signed profile calculation. They do not establish the transfer estimates for the actual integers.

## Check the conditional Lean reduction

Use the [G41 Lean environment](LEAN.md) with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The following prepares the environment outside the checkout. If already installed, set the two exported paths to the corresponding toolchain and Lake directory.

```bash
work=$(mktemp -d)
git clone --filter=blob:none --no-checkout \
  https://github.com/google-deepmind/formal-conjectures.git "$work/formal"
cd "$work/formal"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env lean --version
export G41B_LEAN_ROOT="$(lean --print-prefix)"
export G41B_LAKE_ROOT="$(pwd -P)/.lake"
test "$(git -C "$G41B_LAKE_ROOT/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$erdos"
bash g41/joint/formal/check.sh | cmp - g41/joint/formal/checked.txt
```

With both dependencies available, `bash g41/joint/check.sh` runs all five numerical comparisons and the Lean comparison. The [saved Lean output](joint/formal/checked.txt) covers 43 modules, 23 axiom reports on the new declarations and 14 dependency checks. The [audit](joint/formal/JointAudit.lean) walks dependencies of the specified declarations. A full kernel replay of all Mathlib proofs lies outside this check.

## Earlier investigations and packaging

The [earlier alternative](alternate/Checks.md) includes source builds on 4.33.1 and 4.35.0. Follow [the original setup](../original/REBUILD.md) for the latter. The optional cached run in the reserve notes requires an old compiled archive. Use the source builds for a fresh checkout.

The [score](credit/README.md), [excess](bias/README.md), [direct separation](direct/README.md) and [pair](pair/README.md) directories contain earlier attempts. Some exploratory scripts need NumPy or SciPy. If using them, provision a local Python 3.12 image with NumPy 2.5.1 and SciPy 1.18.0 and set `G41B_PYTHON_IMAGE` to its full local Docker image ID beginning with `sha256:`. Floating searches propose candidates and can vary by environment. Their results do not replace the exact certificates.

The public launchers use explicit local paths and a pinned public image. The proof sources and checked arithmetic records retain their original bytes. Research Workspace (RW) files with extension `.rw` are JSON exports of exploratory calculations. The exports omit internal job, account and session metadata. They retain declared assumptions, outputs and failures, including the [rounding correction](joint/rw/README.md). They are not required to run the proof and arithmetic checks. The [collection credits](../CREDITS.md) apply throughout.
