import Lean.CoreM
import Lean.Util.FoldConsts

/- Adapted from PairAudit.lean. Check the declaration graph of each conditional result. The ordinary
Lean checker compiled all the new sources before this read-only walk.
This diagnostic does not replay the entire imported Mathlib kernel. -/
open Lean

def rejected : List Name :=
  [`Gap287.G41.Loaded.single, `Gap287.G41.PrimeReturn.single,
   `Gap287.G41.BV.Input, `Gap287.G41.Endpoint.Input, `Gap287.KimSarnak,
   `Gap287.G41.ClassicalTransfer.physical_power, `Gap287.Signed.complete_classical,
   `Gap287.G41.Moment.Pairs, `Gap287.G41.Main.Pair, `Gap287.G41.Grouped.Works,
   `Gap287.G41.Grouped.Transfer, `Gap287.G41.Grouped.Joint,
   `Gap287.G41.Moment.Local, `Gap287.G41.Main.Single, `Gap287.G41.Moment.long,
   `Gap287.G41.Direct.Projection, `Gap287.G41.Direct.Pair.cross, `Gap287.G41.Direct.Signed.U₂,
   `Gap287.G41.Credit.D, `Gap287.G41.Credit.surplus,
   `Gap287.G41.Moment.Arc.separated, `Gap287.G41.Moment.Arc.energy, `sorryAx]

unsafe def traceDependencies (env : Environment) (start : Name) (needed : List Name) (extra : List Name := []) : IO Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [start]
  let mut axes : List Name := []
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    let some ci := env.constants.map₁[name]? | throw <| IO.userError s!"missing {name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsupported {name}"
    if ci.isAxiom then
      unless name ∈ [`Classical.choice, `propext, `Quot.sound] do
        throw <| IO.userError s!"unexpected axiom {name}"
      axes := name :: axes
    seen := seen.insert name
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := dep :: todo
    match ci with
    | .inductInfo val => todo := val.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | _ => pure ()
  for n in needed do
    unless seen.contains n do throw <| IO.userError s!"{start} did not use {n}"
  for n in rejected ++ extra do
    if seen.contains n then throw <| IO.userError s!"{start} used {n}"
  IO.println s!"Passed {start}, {seen.size} constants, axioms {axes}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `JointGap}] {} fun env => do
    for m in env.header.moduleNames do
      if m.getRoot == `Erdos287 || m == `G41Loaded then
        throw <| IO.userError s!"unexpected imported module {m}"
    IO.println s!"Imported {env.header.moduleNames.size} modules, no Erdos287 or G41Loaded"
    IO.println s!"Rejected {rejected}"
    let clean := [`Gap287.G41.Moment.one, `Gap287.G41.Moment.count,
      `Gap287.G41.Credit.primeMass, `Gap287.G41.Credit.J, `Gap287.G41.Credit.occupiedMass,
      `Gap287.G41.Direct.Signed.off, `Gap287.G41.Direct.Signed.Estimates,
      `Gap287.G41.Direct.Joint.Fits, `Gap287.G41.Direct.Separated]
    let win := [`Gap287.G41.Direct.Joint.window, `Gap287.G41.Moment.Arc.shift,
      `Gap287.G41.Direct.inGroup, `Gap287.G41.Moment.labelSet]
    let actual := [`Gap287.G41.Main.Data.test, `Gap287.G41.Direct.Pair.F23,
      `Gap287.G41.Direct.Pair.eligible, `Gap287.G41.Direct.Joint.weight,
      `Gap287.G41.Moment.short, `Gap287.G41.Direct.Joint.least, `Finset.inf'] ++ win
    IO.println s!"Composite test expressions also reject {clean}"
    traceDependencies env `Gap287.G41.Direct.Joint.perGroup win clean
    traceDependencies env `Gap287.G41.Direct.Joint.perTriple win clean
    traceDependencies env `Gap287.G41.Direct.Joint.least
      [`Gap287.G41.Moment.short, `Finset.inf'] clean
    traceDependencies env `Gap287.G41.Direct.Joint.Six
      (`Gap287.G41.Direct.Joint.perGroup :: actual) (`Gap287.G41.Direct.Joint.perTriple :: clean)
    traceDependencies env `Gap287.G41.Direct.Joint.EightHalf
      (`Gap287.G41.Direct.Joint.perTriple :: actual) (`Gap287.G41.Direct.Joint.perGroup :: clean)
    let identity := [`Gap287.G41.Direct.Joint.cost_identity, `Gap287.G41.Moment.Arc.shifted,
      `Gap287.G41.Direct.Joint.supported, `Gap287.G41.Direct.Signed.off_grouped]
    let chosen := [`Gap287.G41.Moment.Arc.cover, `Gap287.G41.Direct.Joint.cover,
      `Gap287.G41.Direct.Joint.charged_eq] ++ identity
    let bound := [`Gap287.G41.Direct.Signed.with_composites, `Gap287.G41.Direct.Signed.switched,
      `Gap287.G41.Direct.Joint.budget_bound] ++ chosen
    let cap := [`Gap287.G41.Direct.Joint.least_bound, `Gap287.G41.Direct.Joint.point_lower,
      `Gap287.G41.Direct.Joint.group_lower] ++ chosen
    let both := [`Gap287.G41.Direct.Joint.cap6, `Gap287.G41.Direct.Joint.cap85,
      `Gap287.G41.Direct.Joint.triple_lower] ++ bound ++ cap
    let witness := [`Gap287.G41.Direct.Joint.low_cost, `Gap287.G41.Direct.Joint.occupied,
      `Gap287.G41.Direct.Joint.many, `Gap287.G41.Direct.Joint.light,
      `Gap287.G41.Moment.countCard] ++ bound
    traceDependencies env `Gap287.G41.Direct.Joint.charged_eq identity
    traceDependencies env `Gap287.G41.Direct.Joint.under_failure bound
    traceDependencies env `Gap287.G41.Direct.Joint.cap6 cap
      [`Gap287.G41.Direct.Joint.triple_lower, `Gap287.G41.Direct.Signed.Estimates]
    traceDependencies env `Gap287.G41.Direct.Joint.cap85
      ([`Gap287.G41.Direct.Joint.triple_lower, `Gap287.G41.Direct.Joint.triple_le_group] ++ cap)
      [`Gap287.G41.Direct.Signed.Estimates]
    traceDependencies env `Gap287.G41.Direct.Joint.necessary both
    traceDependencies env `Gap287.G41.Direct.Joint.witness witness
    traceDependencies env `Gap287.G41.Direct.Joint.consequences
      ([`Gap287.G41.Direct.Pair.test, `Gap287.G41.Direct.Joint.witness] ++ both ++ witness ++ actual)
    let viaTests := [`Gap287.G41.Direct.Pair.test, `Gap287.G41.Direct.Joint.separate6,
      `Gap287.G41.Direct.Joint.separate85, `Gap287.G41.Direct.Joint.necessary] ++ both ++ actual
    traceDependencies env `Gap287.G41.Direct.Joint.separate viaTests
    traceDependencies env `Gap287.G41.Direct.Joint.gap
      ([`Gap287.G41.Direct.Joint.separate, `Gap287.G41.Direct.from_separation,
        `Gap287.G41.Grouped.extractPair] ++ viaTests)
