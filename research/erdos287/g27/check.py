"""Check the G27 interval table and replay the standalone Lean certificate."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MODULE = "G27Portable"
SHA256 = "18c3362f7ecfec170683fc62d7d7e49ba1c24663dedf03bcbd911abe2a64c18f"
NAMES = ["Gap287.G27." + n for n in ("extension", "endpoints", "missing", "gap", "orderedGap")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = [
    "-j1",
    "-s65536",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-DElab.async=false",
    "-DwarningAsError=true",
]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def inputs():
    raw = (HERE / f"{MODULE}.lean").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SHA256, "Changed Lean source")
    text = raw.decode("utf-8")
    imports = re.findall(r"^import (\S+)", text, re.M)
    require(imports and all(m.startswith("Mathlib.") for m in imports), "Unexpected imports")

    # The Lean file already contains every row. Check the short reference
    # table against it, then recompute the endpoints with exact integers.
    rows = (HERE / "rows.txt").read_text(encoding="utf-8").splitlines()
    blocks = re.findall(r"^  exact band (.*)$", text, re.M)
    require(len(rows) == len(blocks) == 38, "Expected 38 intervals")
    previous = 5**24 * 2**16945
    for i, (line, block) in enumerate(zip(rows, blocks), 1):
        expected = re.findall(r"\((\w+) := (\d+)\)", block)
        require([key for key, _ in expected] == ["p", "e", "a", "b", "K", "D"], f"Malformed link {i}")
        p, e, a, b, k, d = [int(value) for _, value in expected]
        require(line.split() == [str(x) for x in (p, e, a, b, k)], f"Table mismatch at row {i}")
        t = p**e
        low, high = previous + 1, (k + 1) * t - 1
        require(0 < b < a <= k < p and e > 0, f"Invalid parameters at row {i}")
        require(d > 0 and all(d % j == 0 for j in range(1, k + 1)), f"Invalid divisor at row {i}")
        require(max(8 * b * t, a * t + 1) <= low <= high, f"Invalid lower bound at row {i}")
        require(10 * high <= 27 * a * t, f"Invalid upper bound at row {i}")
        previous = high
    require(previous == 29 * 1066001**849 - 1, "Unexpected final endpoint")
    require(10**5119 <= previous < 10**5120, "Unexpected digit count")
    print(f"{SHA256}  {MODULE}.lean")
    print("PASS source hash, Mathlib imports and 38 interval boundaries (5,120-digit endpoint)", flush=True)
    return raw


def run(cmd, cwd, env):
    result = subprocess.run(
        cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    out = result.stdout
    if result.returncode or re.search(r"PANIC|sorry|error:|warning:|Lean\.ofReduceBool|Lean\.trustCompiler", out):
        raise SystemExit(f"Check failed for {cmd}\n{out[-4000:]}")
    print(out.rstrip(), flush=True)
    return out


def reports(log):
    found = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$", log, re.M)
    require([name for name, _ in found] == NAMES, f"Unexpected theorem reports\n{log[-2000:]}")
    dependencies = [set(re.split(r",\s*", items.strip())) for _, items in found]
    require(all(group <= ALLOWED for group in dependencies), f"Unexpected axiom in {found}")
    return dependencies


def replay(raw):
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
    version = run(["lean", "--version"], Path.cwd(), env)
    require("version 4.33.1," in version, "Expected Lean 4.33.1")
    # Lake can give relative paths. Resolve them before changing directories.
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="erdos287-g27-") as directory:
        work = Path(directory).resolve()
        env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
        (work / f"{MODULE}.lean").write_bytes(raw)
        before = reports(run(["lean", *FLAGS, "-o", f"{MODULE}.olean", f"{MODULE}.lean"], work, env))
        result = run(["leanchecker", "-v", MODULE], work, env)
        require(result.strip() == f"replaying {MODULE}", "Unexpected kernel replay output")
        audit = [f"import {MODULE}", *(f"#print axioms {name}" for name in NAMES)]
        (work / "ReadBack.lean").write_text("\n".join(audit) + "\n", encoding="utf-8")
        after = reports(run(["lean", *FLAGS, "ReadBack.lean"], work, env))
        require(before == after, "Axiom reports changed on fresh import")
    print("PASS G27 kernel replay and five matching axiom reports")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="check the inputs without invoking Lean")
    args = parser.parse_args()
    source = inputs()
    if not args.sources_only:
        replay(source)


if __name__ == "__main__":
    main()
