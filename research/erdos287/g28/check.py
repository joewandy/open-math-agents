"""Verify the G28 inputs and replay the proof using Lean and Mathlib."""

import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE / "proof"
FLAGS = ["-j1", "-s65536", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DElab.async=false", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sources():
    with (HERE / "sources.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    names = {path.stem for path in PROOF.glob("*.lean")}
    require(len(names) == len(rows) == 34 and {r["module"] for r in rows} == names,
            "Unexpected Lean source inventory")
    loaded = {}
    for row in rows:
        name = row["module"]
        text = (PROOF / (name + ".lean")).read_bytes()
        require(hashlib.sha256(text).hexdigest() == row["sha256"], f"Changed source {name}")
        source = text.decode("utf-8")
        for dep in re.findall(r"^import (\S+)", source, re.M):
            require(dep.startswith("Mathlib.") or dep in loaded, f"Unexpected import {dep} in {name}")
        requests = re.findall(r"^#print axioms (\S+)", source, re.M)
        require(len(requests) == len(set(requests)) == int(row["reports"]), f"Report count in {name}")
        require(not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|trustCompiler|ofReduceBool)\b",
                              source), f"Review proof methods in {name}")
        loaded[name] = requests
    print(f"PASS source hashes and import order for {len(loaded)} Lean modules", flush=True)
    return loaded


def run(cmd, work, env):
    result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"{cmd} failed\n{result.stdout[-4000:]}")
    return result.stdout


def reports(name, requests, log):
    lines = re.sub(r",\n +", ", ", log).splitlines()
    require(len(lines) == len(requests), f"Unexpected Lean output for {name}\n{log[-1200:]}")
    checked = {}
    for request, line in zip(requests, lines, strict=True):
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line)
        require(match, f"Invalid report for {name}: {line}")
        theorem, raw = match.groups()
        require(theorem == request or theorem.endswith("." + request), f"Wrong declaration {theorem}")
        deps = frozenset(raw.split(", ")) if raw else frozenset()
        require(deps <= ALLOWED, f"Unexpected axioms in {theorem}: {deps}")
        checked[theorem] = deps
    return checked


def replay(modules):
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
    version = run(["lean", "--version"], Path.cwd(), env)
    require("version 4.33.1," in version, f"Expected Lean 4.33.1, found {version}")
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="g28-") as folder:
        work = Path(folder).resolve()
        paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
        known = {}
        for i, (name, requests) in enumerate(modules.items(), 1):
            filename = name + ".lean"
            shutil.copyfile(PROOF / filename, work / filename)
            output = run(["lean", *FLAGS, "-o", name + ".olean", filename], work, env)
            checked = reports(name, requests, output)
            if name in {"G27Audit", "G28Audit"}:
                require(checked == known, f"Changed reports on import in {name}")
            else:
                require(not known.keys() & checked.keys(), f"Duplicate reports in {name}")
                known.update(checked)
            log = run(["leanchecker", "-v", name], work, env)
            require(log.strip() == "replaying " + name, f"Unexpected replay of {name}: {log}")
            print(f"{i}/{len(modules)}  {name}  {len(checked)} reports", flush=True)
        require(len(known) == 91, f"Expected 91 distinct reports, got {len(known)}")
        print(f"PASS G28: {len(modules)} modules replayed, {len(known)} distinct axiom reports")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--sources-only", action="store_true", help="check Lean source hashes and import order")
    choices.add_argument("--arithmetic-only", action="store_true", help="run the independent finite checks")
    args = parser.parse_args()
    modules = sources()
    if args.arithmetic_only:
        subprocess.run([sys.executable, "-IB", str(HERE / "evidence.py")], check=True)
    elif not args.sources_only:
        replay(modules)


if __name__ == "__main__":
    main()
