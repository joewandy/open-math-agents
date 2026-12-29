"""Check the published inputs, then compile and replay a selected set of Lean modules."""

import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
SOURCES = HERE.parent / "lean"
TARGETS = {
    "obstruction": "StallInfinite",
    "doubling": "DoubleLink",
    "prime-powers": "DirectChoice",
    "upper": "PriorUpper",
    "extension": "LocalBand",
    "previous": "Inspect",
    "grid": "GridInspect",
    "joint": "SevenInspect",
    "second-digit": "MiddleRanges",
    "day27": "Day27Inspect",
    "continuous": "Confirm",
    "contacts": "ContactInspect",
    "isolated": "Review",
    "cuts": "CutReview",
    "ranges": "Recheck",
    "separate": "Reimport",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j1", "-s65536", "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DElab.async=false"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read_inputs():
    with (HERE / "sources.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    actual = {p.relative_to(SOURCES).as_posix() for p in SOURCES.rglob("*.lean")}
    require(len(rows) == len(actual) == 500 and {r["file"] for r in rows} == actual,
            "Unexpected source inventory")
    graph, files = {}, {}
    for row in rows:
        rel = Path(row["file"])
        raw = (SOURCES / rel).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == row["sha256"], f"Changed source {rel}")
        module = ".".join(rel.with_suffix("").parts)
        files[module] = rel
        graph[module] = set()
        for dep in re.findall(r"^import (\S+)", raw.decode("utf-8"), re.M):
            if dep.split(".")[0] not in {"FormalConjectures", "Mathlib"}:
                graph[module].add(dep)
    require(all(s <= files.keys() for s in graph.values()), "Missing local import")
    tuple(TopologicalSorter(graph).static_order())
    return files, graph


def run(cmd, cwd, env):
    r = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    require(r.returncode == 0, f"{cmd} failed\n{r.stdout[-4000:]}")
    return r.stdout


def check_module(name, rel, work, env):
    log = run(["lean", *FLAGS, "-o", str(rel.with_suffix(".olean")), str(rel)], work, env)
    raw = (work / rel).read_text(encoding="utf-8")
    if "declaration uses 'sorry'" in log:
        raise SystemExit(f"Unfinished proof in {rel}")
    reports = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                         log, re.M)
    requested = re.findall(r"^#print axioms (\S+)", raw, re.M)
    require(len(requested) == len(reports), f"Missing axiom reports for {rel}\n{log[-500:]}")
    for theorem, (reported, axioms) in zip(requested, reports):
        require(reported == theorem or reported.endswith("." + theorem),
                f"Expected {theorem}, found {reported}")
        require(not axioms or set(re.split(r",\s*", axioms.strip())) <= ALLOWED,
                f"Unexpected axiom in {reported}: {axioms}")
    replay = run(["leanchecker", "-v", name], work, env)
    require(replay.strip() == "replaying " + name, f"Unexpected replay of {name}: {replay}")
    return len(reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=["all", *TARGETS], nargs="?", default="all")
    parser.add_argument("--sources-only", action="store_true", help="check the inventory without running Lean")
    parser.add_argument("--jobs", type=int, default=1, help="number of concurrent modules")
    args = parser.parse_args()
    require(args.jobs >= 1, "Choose at least one job")
    files, graph = read_inputs()
    chosen = set()
    pending = list(graph) if args.target == "all" else [TARGETS[args.target]]
    while pending:
        m = pending.pop()
        if m not in chosen:
            chosen.add(m)
            pending.extend(graph[m])
    print(f"PASS source hashes for {len(files)} modules. Selected {len(chosen)}.", flush=True)
    if args.sources_only:
        return
    env = os.environ.copy()
    version = run(["lean", "--version"], Path.cwd(), env)
    require("version 4.33.1," in version, f"Expected Lean 4.33.1, found {version}")
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="erdos287-") as folder:
        work = Path(folder).resolve()
        for m in chosen:
            rel = files[m]
            (work / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(SOURCES / rel, work / rel)
        # The working directory changes. Keep Lake's package paths absolute.
        paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
        env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
        order = TopologicalSorter({m: graph[m] for m in sorted(chosen)})
        order.prepare()
        count = total = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            waiting, running = [], {}
            while order.is_active():
                waiting.extend(sorted(order.get_ready()))
                while waiting and len(running) < args.jobs:
                    m = waiting.pop(0)
                    running[pool.submit(check_module, m, files[m], work, env)] = m
                for task in wait(running, return_when=FIRST_COMPLETED).done:
                    m = running.pop(task)
                    total += task.result()
                    order.done(m)
                    count += 1
                    print(f"{count}/{len(chosen)}  {m}", flush=True)
    print(f"PASS {args.target} with {count} modules replayed and {total} axiom reports")


if __name__ == "__main__":
    main()
