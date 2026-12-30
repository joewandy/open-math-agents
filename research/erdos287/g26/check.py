"""Replay G26 with the pinned Mathlib in a temporary directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def arithmetic():
    for name in ("controls", "stress"):
        result = subprocess.check_output([sys.executable, "-IB", HERE / (name + ".py")])
        if result != (HERE / (name + ".txt")).read_bytes():
            raise SystemExit(f"Output differs for {name}")
        print(f"Matched {name}.txt")


def replay():
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.33.1," not in version:
        raise SystemExit(f"Expected Lean 4.33.1, got {version}")
    with tempfile.TemporaryDirectory(prefix="g26-") as work:
        path = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([work, *path]))
        for name in ("WordBound", "LocalBound", "Joined", "Toggle"):
            file = name + ".lean"
            shutil.copyfile(HERE / file, Path(work) / file)
            report = HERE / ("toggle-check.txt" if name == "Toggle" else "join-check.txt")
            expected = [s for s in report.read_text().splitlines() if "depends on axioms:" in s]
            result = subprocess.check_output(
                ["lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                 "-DElab.async=false", "-DwarningAsError=true", "-o", name + ".olean", file],
                cwd=work, env=env, text=True,
            )
            print(result, end="")
            if name == "WordBound":
                pending = expected
            if name == "Toggle":
                pending = expected
            lines = result.strip().splitlines()
            if not lines or lines != pending[:len(lines)]:
                raise SystemExit(f"Axiom report mismatch in {name}")
            pending = pending[len(lines):]
            if name in {"Joined", "Toggle"} and pending:
                raise SystemExit(f"Incomplete axiom reports after {name}")
            subprocess.run(["leanchecker", "-v", name], cwd=work, env=env, check=True)
    print("G26 passed four kernel replays and ten axiom comparisons")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arithmetic-only", action="store_true")
    args = parser.parse_args()
    arithmetic()
    if not args.arithmetic_only:
        replay()
