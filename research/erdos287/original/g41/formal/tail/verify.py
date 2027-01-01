"""Verify the actual Lean 4.35 term after linking the public estimate."""
import hashlib
import os
from pathlib import Path
import re
import subprocess as sp
import sys

here = Path("g41/formal/tail")
assert __debug__ and os.getuid() != 0 and Path.cwd() == Path("/tmp")
assert not list(Path(".").rglob("*.olean"))
sys.path.insert(0, str(here.resolve()))
from adapt import adapt


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def execute(*args):
    run = sp.run(list(args), stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if run.returncode:
        print(run.stdout[:1100], run.stdout[1100:][-1100:])
        raise RuntimeError((args, run.returncode))
    return run.stdout.strip()


def check_predicates(text):
    # The display declarations omit the unused line defining 'terms'.
    # The archive and file identities are in ../h2/Source.md.
    for start, stop, expected in [
        ("def H2 : Prop :=", "\n\nend OMA.", "d933187664bcc0028d5d8c921a6028447f4895fe721f7d4554e46b9e2d075629"),
        ("abbrev L (M : ℕ) :=", "\n\nnamespace Display", "68bbef69f6a3179e9bba76986bccaabda64bff377cff33c53ca72203f7d64097"),
        ("def U : ℕ :=", "\n\nend Display", "aad10bc72c17b85eaf470533920d04d4c0c6e29525edc945a63cc32085fd7ea0"),
    ]:
        assert text.count(start) == 1
        excerpt = text[text.index(start):].split(stop,1)[0]
        assert hashlib.sha256(excerpt.encode()).hexdigest() == expected
    assert text.count("namespace OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1\n") == 1
    assert text.count("namespace Strip29\n") == 1
    assert text.count("namespace Display\n") == 1


version = execute("lean", "--version")
assert "version 4.35.0," in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
print(version)
pinned = (here / "inputs.txt").read_text().strip()
assert execute("python", "-IB", "/tools/check.py") == pinned
print(pinned)
external = Path("/sources/erdos")
for name, pin in {
    "Erdos287/BombieriVinogradov.lean": "6e8a3999274223b34a9e3235988d21e04305f576c6824896d90c776d46c04c2b",
    "Erdos287/Mertens.lean": "1e15ca2d054a16644c79a7cc8960b45d4b94da6d208e47d2f85afa2ddcd1520a",
    "Erdos287/GRH.lean": "27548a517ae122cd8efeb1eb2eeb3c79b8991a019f8a874b322c81c97ec959da",
    "BombieriVinogradov/Definitions/WeightedBombieriVinogradov.lean":
        "571d49dcedf92dfbb968b73fa5bc0f491c85d65352424e2dee847674348a1d56",
    "BombieriVinogradov/Assembly/VaughanMeanValue/TypeIISum.lean": "50ba30b68f119d18e0d3300edcf6a75a7d859bb6bac194e54a4419293a1e6bc2",
    "BombieriVinogradov/Assembly/VaughanMeanValue/TypeIOne.lean": "80409321631d002ba3e34daa72bc7e56d78fc2b4bf5668bf3e710868315e1e78",
    "BombieriVinogradov/Helpers/ArithmeticFunction/NonCoprimeMangoldtBound.lean": "a8f406f1154fceb9250374ecfeb3d55771300185ee4fde6a63ca10149ea1f1fb",
    "BombieriVinogradov/Helpers/DirichletCharacter/ConductorSumReindex.lean": "1c58d6c8d216cecc7a9ae8ae1f2502a5d4fb2ccf02cc8f938d650402ebbbbfe5",
    "BombieriVinogradov/Helpers/DirichletCharacter/FiniteResidueNormBound.lean": "dad86a5c376514fcaab86fc4f59fad065aa1a9a6a4fdfdf5c13c7380205db366",
    "BombieriVinogradov/Helpers/DirichletCharacter/PrimitiveDifference.lean": "b8f38345b1dac757986936eae685fbcd6d0e0694259c35ee88c7cfb2f6d5faab",
    "BombieriVinogradov/Helpers/Nat/DivisorSumComparison.lean": "40f788dd85971860acd4e91b299a2200f9029756fe2250b81ce1648eac37b692",
    "BombieriVinogradov/Helpers/RealAnalysis/QuadraticCumulativeTail.lean": "d92edfc8b59258555814680b6b057b21502d83dd125c2b457d17198da4b74a1b",
    "BombieriVinogradov/Helpers/RealAnalysis/TotientProductWeight.lean": "b5887fa51f7cdc6fbdb58f23d7fa7df91ad42599efd037949efd1d1510d80bc7",
    "BombieriVinogradov/Proof/WeightedBombieriVinogradov/CharacterReduction/Mean.lean": "7a4d230a31c454c272c47da759612a626442d672846597384fcb652134492479",
    "Erdos287/RootDistributionReduction/HBEnvelope.lean": "cdb9b78b8f753d63ce75b8c0f0c884e5c931af0dd6a59f94d67a5ad92d764deb",
    "Erdos287/RootDistributionReduction/TypeIFactors.lean": "7023f598b91fbaf973a7fc36db985dee0691857c670121aa67e63ac3902ca9c0",
    "Erdos287/RootDistributionReduction/TypeIProductWindow.lean": "461bb841d681657f39056ba37360268b519095e31d478fffcaa5d6f811e09f5e",
    "Erdos287/WeightedBV/DivisorMean.lean": "d2621256398f4921cbe1214df6519a4eedc8492d4aa308d0c7ac6e2ddd15cad8",
}.items():
    assert digest(external / name) == pin
    print(name, pin)

# A control file outside the proof deliberately adds an unnecessary assumption.
Path("Guard.lean").write_text("axiom externalInput : True\ntheorem testGuard : True := externalInput\n")
execute("lean", "-j1", "-o", "Guard.olean", "Guard.lean")
closure = ["lean", "-j1", "-DwarningAsError=true", "--run", "/tools/Closure.lean"]
guard = sp.run([*closure, "Guard", "testGuard"], capture_output=True, text=True)
assert guard.returncode != 0 and "unexpected axiom externalInput" in guard.stdout + guard.stderr
print("Control rejected the extra axiom")

flags = "-j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false -DwarningAsError=true".split()
print("lean", *flags)
manifest = here / "sources.sha256"
print("manifest", digest(manifest))
extra = {'BombieriVinogradov.Assembly.VaughanMeanValue.TypeIISum': ['G41SBVHigh'], 'BombieriVinogradov.Helpers.RealAnalysis.QuadraticCumulativeTail': ['G41SBVHigh'], 'BombieriVinogradov.Helpers.DirichletCharacter.FiniteResidueNormBound': ['G41SBVResidue'], 'BombieriVinogradov.Helpers.DirichletCharacter.ConductorSumReindex': ['G41SBVResidue'], 'BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveDifference': ['G41SBVResidue'], 'BombieriVinogradov.Helpers.Nat.DivisorSumComparison': ['G41SBVResidue'], 'BombieriVinogradov.Helpers.RealAnalysis.TotientProductWeight': ['G41SBVResidue'], 'BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Mean': ['G41SBVResidue'], 'BombieriVinogradov.Assembly.VaughanMeanValue.TypeIOne': ['G41SBVLow'], 'Erdos287.WeightedBV.DivisorMean': ['G41SBVCost'], 'BombieriVinogradov.Helpers.ArithmeticFunction.NonCoprimeMangoldtBound': ['G41CenterCost'], 'Erdos287.RootDistributionReduction.TypeIFactors': ['G41HBFactor'], 'Erdos287.RootDistributionReduction.HBEnvelope': ['G41HBFactor'], 'Erdos287.RootDistributionReduction.TypeIProductWindow': ['G41HBWindow']}
built, reports = set(), {}
for line in manifest.read_text().splitlines():
    pin, filename = line.split("  ",1)
    src = Path(filename)
    name = src.stem
    assert src.is_file() and not src.is_symlink() and name not in built and digest(src) == pin
    path = Path(src.name)
    assert not path.exists() and name != "Guard"
    body = adapt(name, src.read_text())
    if name == "G41Sloan":
        check_predicates(src.read_text())
        check_predicates(body)
    assert not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|sorryAx|trustCompiler|ofReduceBool)\b", body)
    for m in re.findall(r"^import (\S+)", body, re.M):
        assert m in built or m.startswith("Mathlib.") or (
            m == "Erdos287.BombieriVinogradov" and name == "G41Loaded") or (
            m == "Erdos287.Mertens" and name == "G41Application") or name in extra.get(m, ())
    path.write_text(body)
    result = execute("lean", *flags, "-o", name+".olean", path.name)
    assert Path(name+".olean").stat().st_size > 0
    queries = re.findall(r"^#print axioms (\S+)$", body, re.M)
    lines = re.sub(r",\n +", ", ", result).splitlines()
    assert len(lines) == len(queries), (name, lines[:3])
    for query, report in zip(queries, lines, strict=True):
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", report)
        assert m and (m[1] == query or m[1].endswith("."+query)), (name, query, report)
        deps = set(m[2].split(", ") if m[2] else ())
        assert deps <= {"propext", "Quot.sound", "Classical.choice"} and m[1] not in reports
        reports[m[1]] = deps
    print(name, digest(path), len(queries))
    built.add(name)

final = [
    "Gap287.G41.Receipt.lowerDigits",
    "Gap287.G41.Receipt.exactTarget",
    "Gap287.G41.Receipt.lowerOrder",
    "Gap287.G41.Receipt.dayAboveCut",
    "Gap287.G41.Receipt.dayBelowTop",
    "Gap287.G41.Receipt.belowTop",
    "Gap287.G41.Receipt.obstruction",
    "Gap287.G41.Receipt.pair",
    "Gap287.G41.Receipt.grid",
    "Gap287.G41.Receipt.fromMean",
    "Gap287.G41.H2.receipt",
    "Gap287.G41.H2.dayGrid",
    "Gap287.G41.H2.dayMean",
    "Gap287.G41.H2.at8200",
    "Gap287.G41.H2.failInterval",
    "Gap287.G41.SBV.high",
    "Gap287.G41.SBV.low",
    "Gap287.G41.SBV.nonunit",
    "Gap287.G41.SBV.raw",
    "Gap287.G41.SBV.arrays",
    "Gap287.G41.SBV.uniformCost",
    "Gap287.G41.SBV.average",
    "Gap287.G41.Large.cap",
    "Gap287.G41.Large.paysRare",
    "Gap287.G41.Large.primeEdge",
    "Gap287.G41.Large.support",
    "Gap287.G41.Large.original",
    "Gap287.G41.Large.gap",
    "Gap287.G41.Large.at8200",
    "Gap287.G41.Large.receipt",
    "Gap287.G41.Large.failure",
    "Gap287.G41.Center.direct",
    "Gap287.G41.Center.list",
    "Gap287.G41.Center.previous",
    "Gap287.G41.Thin.prime",
    "Gap287.G41.Thin.list",
    "Gap287.G41.Thin.costed",
    "Gap287.G41.Ordered.pair",
    "Gap287.G41.HB.Overlap.reduction",
    "Gap287.G41.Boxes.smoothPair",
    "Gap287.G41.Boxes.primeBound",
    "Gap287.G41.Boxes.orderedBound",
    "Gap287.G41.Boxes.centered",
    "Gap287.G41.Boxes.original",
    "Gap287.G41.Boxes.gap",
    "Gap287.G41.Boxes.receipt",
    "Gap287.G41.Boxes.at8200"
]
assert name == "G41Boxes" and len(built) == 296
print("Checked",len(built),"modules and",len(reports),"dependency reports")
for target in final:
    print(target, sorted(reports[target]))
# Replay every reachable proof, including the imported result and all G41 applications.
sp.run([*closure, "G41Boxes", *final], check=True)
events = dict(line.split() for line in Path("/sys/fs/cgroup/memory.events").read_text().splitlines())
assert events["oom"] == events["oom_kill"] == "0"
print("PASS common large modulus cutoff, exceptional divisors, both centered kernels and charged interval cuts. Signed rectangles in Boxes.required remain open.")
