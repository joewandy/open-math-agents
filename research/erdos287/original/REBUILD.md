# Rebuild the original G41 proof

This checks the upper and lower parts of Sloan's Erdős 287 receipt 164637. The final target `Gap287.G41.Joint.receipt` equates its H2 to the remaining strict middle interval. Proving the middle statement is a separate problem. This version uses the original spectral estimates and a prime distribution proof whose dependencies include the vendored Dirichlet GRH development.

## What to prepare

Run the blocks below in a **single Bash shell** from the `original` directory containing `g39/signed`, `g41/formal` and `rebuild-inputs.sha256`. Preserve all relative paths, file bytes and LF endings. Use an ordinary non-root Linux x86-64 account with Docker, cgroup v2, GNU tar with zstd, GNU coreutils, findutils, awk, sed, curl and Python 3.12. A previous provisioned tree used about 27 GiB. Allow additional space for the image, temporary data and output archives. Use a local writable filesystem with executable files and symlink support.

Each proof container uses two CPUs with a 9 or 12 GiB memory limit and swap disabled. Run the stages sequentially. Docker needs enough memory for its largest container plus headroom. Allow network access on the host for the pinned public downloads. The proof containers require no network. Their checks cover non-root execution, a read-only root filesystem, resource limits and other isolation settings.

Check the scripts against the release before running them. The first manifest covers the setup files and the eight proof manifests. Together they name 674 distinct local inputs. The repaired driver and its [verification record](replay/README.md) have a separate manifest. The final command in the first block of checks verifies the saved joint log against its seal. The other seal entry describes a generated source archive from the run.

```bash
set -euo pipefail
umask 077
test "$(id -u)" -ne 0
a=g41/formal/analytic
s=g39/signed
for m in rebuild-inputs.sha256 "$a"/{joint,tools,base,lower,inspection,sources}.sha256 \
         g41/formal/tail/{tools,sources}.sha256; do
  sha256sum --check --strict --quiet "$m"
done
(cd replay && sha256sum --check --strict --quiet SHA256SUMS)
(cd evidence && grep -E '  joint[.]log$' join.seal | sha256sum --check --strict)

# Choose an existing parent outside the checkout with enough free space.
work=$(mktemp -d "$HOME/g41-rebuild.XXXXXXXX")
printf 'Output directory: %s\n' "$work"
export L="$work/lean"
export LIMG=python@sha256:d1f53c761efb83cc3c238a8ee02e85384c7482f2b282fcbc817e5a38e3d55cd7
docker image inspect "$LIMG" >/dev/null 2>&1 || docker pull "$LIMG"
```

## Acquire the witnesses and library inputs

The lower stage reads [Vasil Zakiev's witness files](https://github.com/wargoblin/erdos-287-lean/tree/a02956c8bd80b3b7afcbfef79ce04030e0b91c0d/Lean) from an exact GitHub archive. Leave the downloaded archive compressed.

```bash
curl -fsSL --proto '=https' --retry 3 --connect-timeout 15 \
  'https://codeload.github.com/wargoblin/erdos-287-lean/tar.gz/a02956c8bd80b3b7afcbfef79ce04030e0b91c0d' \
  -o "$work/proof.tar.gz"
(cd "$work" && printf '%s\n' \
  '11a6d0698229197f8db6ac7508f71a877920f03b09315e5c8a7b9a08dbe13315  proof.tar.gz' \
  | sha256sum --check --strict)

bash "$s/prepare.sh" "$L" >"$work/prepare.log" 2>&1
```

The preparation script fetches [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), [the pinned upstream Erdős project](https://github.com/Galuisss/erdos-287-lean/tree/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef) and its packages. `g39/signed/tools/pinned.json` lists all ten source revisions, including Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The script checks `archives.sha256` before extraction, checks the generated selections against `selections.sha256`, then verifies the digest of the sorted checksums of all 9,031 library cache files. Mathlib uses that precompiled cache.

If a public download has disappeared, the optional second argument to `prepare.sh` is an absolute path to an existing provisioned directory with the matching `setup/` archives and `cache/*.ltar` files. Use a fresh destination. Stop on missing or changed inputs and retain the logs. A different toolchain or changed digest requires a new validation.

## Build the upstream targets

The classical G39 targets are only the first part of the preparation. Install both G41 targets into that same isolated Lake tree before running the base stage. The copy under `$L/build` is writable only in the designated build steps.

```bash
bash "$s/rebuild.sh" "$L" >"$work/classical.log" 2>&1
bash "$s/offline.sh" math lake --packages=/tools/override.json --no-cache --fail-fast build \
  Erdos287.BombieriVinogradov:olean Erdos287.Mertens:olean \
  >"$work/prime-inputs.log" 2>&1
bash "$s/readonly.sh" math python -IB /tools/check.py >"$work/inputs.log" 2>&1
```

Build only the listed targets. The next stages expect certain additional modules to be absent from the prebuilt tree, and compile them in fresh containers.

## Check the two ends

Each driver creates its output directory. Keep the complete output directories through the joint check. If a stage fails, inspect its log and use an unused destination for the retry.

```bash
bash "$a/base.sh" "$L" "$work/base"
bash "$a/upper.sh" "$L" "$work/base" "$work/upper"
bash "$a/inspect.sh" "$work/upper"
bash "$a/lower.sh" "$L" "$work/proof.tar.gz" "$work/lower"

(cd "$work/base"  && sha256sum --strict --check base.seal)
(cd "$work/upper" && sha256sum --strict --check checked.seal)
(cd "$work/lower" && sha256sum --strict --check windows.seal)
```

| Record | Expected result |
|---|---|
| `base/base.log` | 47 named theorems replayed, 296 original modules and 153 additional upstream modules |
| `upper/checked.log` | 38 named theorems replayed with 617 local modules and 155 additional upstream modules |
| Upper inspection | 330 archived inputs match the checkout |
| `lower/windows35.txt` | 3,850 rows from 241 witness blocks, 965 fresh builds and 965 kernel replays |

The upper totals already include the base modules. The lower driver adapts the generator in its output directory to the same Lean 4.35.0 compiler. It compares source hashes and per-declaration axiom reports with the earlier Lean 4.33.1 ledger.

## Join and verify

Use the supplied repaired driver. The historical `g41/formal/analytic/join.sh` omits a module sidecar needed to load the upper archive. The repaired driver checks the input inventories and recompiles the affected upstream module in isolation, requiring byte identity with the archived object. In the disposable copy it also expands the cutoff symbolically in the proof of `G41Joint.same` to avoid evaluating its enormous power tower. The statement stays unchanged. If the inventories differ, investigate before trusting the result.

```bash
bash replay/join-repaired.sh "$L" "$work/upper" "$work/lower" "$work/joint"
(cd "$work/joint" && sha256sum --strict --check join.seal)
grep -Fx 'Fresh kernel replay succeeded for 33 named theorems' "$work/joint/joint.log"
```

Require all stages to exit successfully. A fresh setup or a partial rerun that fails a checksum does not pass. The 33 joint targets are in `g41/formal/analytic/joint-targets.txt`. The final check traverses the selected declarations and their dependencies with the Lean kernel. Its permitted axioms are propositional extensionality, classical choice and quotient soundness. The toolchain, source-to-object correspondence and interpretation of the mathematical statements remain trust boundaries. Separate successful endpoint logs by themselves do not establish the joint result.
