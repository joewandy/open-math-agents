"""Check the G29 sources, arithmetic controls and Lean proofs in a fresh build."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE / "lean"
# Local import order, namespace below Gap287 and number of axiom reports.
MODULES = {
    "Exclusion": ("", 2),
    "RenewCap": ("G23.RenewRow.", 7),
    "RenewOmit": ("G23.RenewRow.", 4),
    "Complement": ("G24.", 7),
    "CubicPrime": ("G23.CubicPrime.", 11),
    "FinitePower": ("G23.FinitePower.", 4),
    "MassWindow": ("", 1),
    "G29Rows": ("G29.", 14),
    "G29Prime": ("G29.", 11),
    "G29Band": ("G29.", 10),
    "G29Audit": ("G29.", 9),
}
CONTROLS = {
    "emit": "lean/G29Rows.lean",
    "primes": "lean/G29Prime.lean",
    **{name: f"controls/{name}.txt" for name in ("audit", "test", "extra", "caps")},
}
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
    expected = {f"lean/{m}.lean" for m in MODULES} | set(CONTROLS.values())
    expected |= {f"controls/{k}.py" for k in CONTROLS} | {"controls/links.txt"}
    files = set()
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(
            name in expected and name not in files, f"Unexpected manifest entry {name}"
        )
        raw = (HERE / name).read_bytes()
        require(hashlib.sha256(raw).hexdigest() == digest, f"Changed source {name}")
        files.add(name)
    require(files == expected, f"Missing manifest entries {expected - files}")
    require(
        {p.stem for p in LEAN.glob("*.lean")} == MODULES.keys(),
        "Unexpected Lean inventory",
    )
    sources = {}
    for name in MODULES:
        source = (LEAN / f"{name}.lean").read_text(encoding="utf-8")
        for dep in re.findall(r"^import (\S+)", source, re.M):
            require(
                dep in sources or dep.startswith("Mathlib."),
                f"Unknown import {dep} in {name}",
            )
        require(
            not re.search(
                r"\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|trustCompiler|ofReduceBool)\b",
                source,
            ),
            f"Unexpected proof construct in {name}",
        )
        sources[name] = source
    print(
        f"PASS {len(files)} input hashes and {len(sources)} local modules", flush=True
    )
    return sources


def controls():
    for name, expected in CONTROLS.items():
        script = HERE / "controls" / f"{name}.py"
        actual = subprocess.check_output([sys.executable, "-IB", str(script)])
        require(
            actual == (HERE / expected).read_bytes(),
            f"{name} disagrees with {expected}",
        )
        print(f"PASS {name}.py reproduces {expected}", flush=True)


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


def compile_and_replay(work, env, name, source, namespace, count):
    requested = re.findall(r"^#print axioms ([\w.]+)$", source, re.M)
    require(
        len(requested) == len(set(requested)) == count,
        f"Unexpected report count in {name}",
    )
    if name != "G29Read":
        require(
            re.findall(r"^theorem ([\w.]+)", source, re.M) == requested,
            f"Incomplete axiom audit in {name}",
        )
    (work / f"{name}.lean").write_text(source, encoding="utf-8")
    log = run(["lean", *FLAGS, "-o", f"{name}.olean", f"{name}.lean"], work, env)
    lines = re.sub(r",\n +", ", ", log).splitlines()
    require(len(lines) == count, f"Unexpected Lean output in {name}\n{log}")
    reports = {}
    for short, line in zip(requested, lines, strict=True):
        match = re.fullmatch(
            r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)",
            line,
        )
        require(match, f"Unexpected axiom report {line}")
        reported, assumptions = match.groups()
        target = short if short.startswith("Gap287.") else "Gap287." + namespace + short
        require(reported == target, f"Expected {target}, found {reported}")
        deps = set(assumptions.split(", ")) if assumptions else set()
        require(deps <= ALLOWED, f"Unexpected axiom in {reported} {deps - ALLOWED}")
        reports[reported] = deps
    replay = run(["leanchecker", "-v", name], work, env)
    require(
        replay.strip() == "replaying " + name, f"Unexpected replay of {name}\n{replay}"
    )
    print(f"PASS {name}, {count} axiom reports and kernel replay", flush=True)
    return reports


def proofs(sources):
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
    version = run(["lean", "--version"], Path.cwd(), env)
    require("version 4.33.1," in version, f"Expected Lean 4.33.1, found {version}")
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="g29-") as folder:
        work = Path(folder).resolve()
        paths = [
            str(Path(p).resolve())
            for p in env.get("LEAN_PATH", "").split(os.pathsep)
            if p
        ]
        env["LEAN_PATH"] = os.pathsep.join([str(work), *paths])
        known = {}
        for name, (namespace, count) in MODULES.items():
            text = sources[name]
            if name == "CubicPrime":
                # Expose digits_spec and low_digit to the separate import, in this build only.
                require(
                    text.count("private theorem ") == 2, "Unexpected private theorems"
                )
                text = text.replace("private theorem ", "theorem ")
            reports = compile_and_replay(work, env, name, text, namespace, count)
            require(known.keys().isdisjoint(reports), f"Duplicate report in {name}")
            known.update(reports)
        require("Gap287.G29.result" in known, "Missing G29 result")
        read = "import G29Audit\n\n" + "".join(
            f"#print axioms {n}\n" for n in [*known, "Gap287.window"]
        )
        fresh = compile_and_replay(work, env, "G29Read", read, "", len(known) + 1)
        fresh.pop("Gap287.window")
        require(fresh == known, "Axiom reports changed on fresh import")
        print(
            f"PASS {len(known)} matching reports plus Gap287.window and {len(MODULES) + 1} replays"
        )
        print(
            "Gap287.G29.result depends on",
            ", ".join(sorted(known["Gap287.G29.result"])),
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--sources-only",
        action="store_true",
        help="verify inputs and local imports only",
    )
    mode.add_argument(
        "--controls-only", action="store_true", help="check inputs and Python outputs"
    )
    mode.add_argument(
        "--proof-only", action="store_true", help="check inputs and Lean proofs"
    )
    args = parser.parse_args()
    sources = read_inputs()
    if args.sources_only:
        return
    if not args.proof_only:
        controls()
    if not args.controls_only:
        proofs(sources)


if __name__ == "__main__":
    main()
