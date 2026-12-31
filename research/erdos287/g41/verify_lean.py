"""Check G41 and its Lean prerequisites in a fresh build. Use --all for G30–G41."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE_PIN = "375a8269309270cd1d592d254031abfcae8bb5b2864c3b2a13c1d74f60e7b8ad"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FLAGS = [
    "-j1",
    "-s65536",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-DElab.async=false",
    "-DwarningAsError=true",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read_inputs():
    files = [ROOT / "lean" / f"{m}.lean" for m in ("Exclusion", "MassWindow")]
    for i in range(30, 42):
        files.extend((ROOT / f"g{i}").rglob("*.lean"))
    sources = {}
    inventory = []
    for path in sorted(files):
        name = path.stem
        require(not path.is_symlink() and name not in sources, f"Invalid input {path}")
        raw = path.read_bytes()
        rel = path.relative_to(ROOT).as_posix()
        inventory.append(f"{sha256(raw).hexdigest()}  {rel}\n")
        sources[name] = raw.decode("utf-8")
    pin = sha256("".join(inventory).encode()).hexdigest()
    require(pin == SOURCE_PIN, f"Unexpected Lean source inventory or contents: {pin}")
    print(f"PASS {len(files)} Lean inputs, inventory SHA-256 {pin}", flush=True)
    return sources


def plan(sources, all_modules):
    """Visit each local dependency once, before any module importing it."""
    ordered = {}
    active = set()

    def visit(name):
        if name in ordered:
            return
        require(name in sources, f"Missing local import {name}")
        require(name not in active, f"Circular import of {name}")
        active.add(name)
        source = sources[name]
        for dep in re.findall(r"^import (\S+)$", source, re.M):
            if not dep.startswith("Mathlib."):
                visit(dep)
        active.remove(name)
        (namespace,) = re.findall(r"^namespace (\S+)$", source, re.M)
        requested = re.findall(r"^#print axioms (\S+)$", source, re.M)
        declared = re.findall(r"^theorem (\S+)", source, re.M)
        require(
            requested
            and declared == requested
            and len(set(requested)) == len(requested),
            f"Unexpected theorem or report list in {name}",
        )
        ordered[name] = [f"{namespace}.{n}" for n in requested]

    for name in sources:
        if all_modules or name.startswith("G41"):
            visit(name)
    print(f"PASS {len(ordered)} modules in local import order", flush=True)
    return ordered


def run(command, work, env):
    result = subprocess.run(
        command,
        cwd=work,
        env=env,
        encoding="utf-8",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(result.returncode == 0, f"{command} failed\n{result.stdout}")
    return result.stdout


def check_module(work, env, name, text, expected):
    (work / f"{name}.lean").write_bytes(text.encode("utf-8"))
    log = run(["lean", *FLAGS, "-o", f"{name}.olean", f"{name}.lean"], work, env)
    lines = re.sub(r",\n +", ", ", log).splitlines()
    require(len(lines) == len(expected), f"Unexpected Lean output for {name}\n{log}")
    reports = {}
    for target, line in zip(expected, lines, strict=True):
        match = re.fullmatch(
            r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)",
            line,
        )
        require(match and match[1] == target, f"Unexpected report for {target}: {line}")
        deps = set(match[2].split(", ")) if match[2] else set()
        require(deps <= ALLOWED, f"Unexpected axiom in {target}: {deps - ALLOWED}")
        reports[target] = deps
    output = run(["leanchecker", "-v", name], work, env)
    require(
        output.strip() == f"replaying {name}", f"Unexpected replay output\n{output}"
    )
    print(f"PASS {name}, {len(reports)} axiom reports and kernel replay", flush=True)
    return reports


def verify(sources, stages, work):
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
    env["LEAN_NUM_THREADS"] = "1"
    paths = [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p
    ]
    env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
    version = run(["lean", "--version"], work, env).strip()
    require(
        "version 4.33.1," in version and LEAN_COMMIT in version,
        f"Wrong Lean: {version}",
    )
    print(version, flush=True)
    known = {}
    built = []
    for i, (reader, modules) in enumerate(stages.items(), start=1):
        for name, targets in modules.items():
            if name in built:
                continue
            reports = check_module(work, env, name, sources[name], targets)
            require(known.keys().isdisjoint(reports), f"Duplicate reports in {name}")
            known.update(reports)
            built.append(name)
        audit = "".join(f"import {m}\n" for m in built)
        audit += "\n" + "".join(f"#print axioms {t}\n" for t in known)
        fresh = check_module(work, env, reader, audit, known)
        require(fresh == known, "Axiom reports changed on fresh import")
        print(
            f"PASS {len(known)} matching reports after fresh import and {len(built) + i} kernel replays in total",
            flush=True,
        )
        print(
            "Observed axioms:",
            ", ".join(sorted(set().union(*known.values()))),
            flush=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all", action="store_true", help="include all G30–G41 modules"
    )
    parser.add_argument(
        "--sources-only", action="store_true", help="stop before running Lean"
    )
    args = parser.parse_args()
    sources = read_inputs()
    stages = {"G41Read": plan(sources, False)}
    if args.all:
        stages["G30To41Read"] = plan(sources, True)
    if not args.sources_only:
        with tempfile.TemporaryDirectory(prefix="g41-") as tmp:
            verify(sources, stages, Path(tmp).resolve())


if __name__ == "__main__":
    main()
