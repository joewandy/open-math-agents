import Lean.CoreM
import Lean.Util.FoldConsts

/- Adapted from CreditAudit.lean. Check the declaration graph of each conditional result. The ordinary
Lean checker compiled all the new sources before this read-only walk.
This diagnostic does not replay the entire imported Mathlib kernel. -/
open Lean

def rejected : List Name :=
  [`Gap287.G41.Loaded.single, `Gap287.G41.PrimeReturn.single,
   `Gap287.G41.BV.Input, `Gap287.G41.Endpoint.Input, `Gap287.KimSarnak,
   `Gap287.G41.ClassicalTransfer.physical_power, `Gap287.Signed.complete_classical,
   `Gap287.G41.Moment.Pairs, `Gap287.G41.Main.Pair, `Gap287.G41.Grouped.Works,
   `Gap287.G41.Grouped.Transfer, `Gap287.G41.Grouped.Joint,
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

def noLong : List Name :=
  [`Gap287.G41.Direct.Projection, `Gap287.G41.Moment.long, `Gap287.G41.Moment.Local,
   `Gap287.G41.Main.Single]

def noSwitch : List Name :=
  [`Gap287.G41.Direct.B, `Gap287.G41.Grouped.remainder, `Gap287.G41.Direct.Inputs,
   `Gap287.G41.Direct.Tight, `Gap287.G41.Credit.D]

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `DirectGap}] {} fun env => do
    for m in env.header.moduleNames do
      if m.getRoot == `Erdos287 || m == `G41Loaded then
        throw <| IO.userError s!"unexpected imported module {m}"
    IO.println s!"Imported {env.header.moduleNames.size} modules, no Erdos287 or G41Loaded"
    IO.println s!"Rejected {rejected}"
    IO.println s!"Unprojected tests also reject {noLong}"
    IO.println s!"Moment criteria also reject {noSwitch}"
    let count := [`Gap287.G41.Credit.count_identity, `Gap287.G41.Direct.expansion]
    let geom := [`Gap287.G41.Credit.surplus, `Gap287.G41.Credit.atMostThree]
    let proj := [`Gap287.G41.Direct.flexible, `Gap287.G41.Credit.atMostThree]
    for n in [`Gap287.G41.Direct.payment_plain, `Gap287.G41.Direct.full_payment,
              `Gap287.G41.Direct.edge_payment] do
      traceDependencies env n count noLong
    for n in [`Gap287.G41.Direct.direct_plain, `Gap287.G41.Direct.full_direct,
              `Gap287.G41.Direct.edge_direct] do
      traceDependencies env n (count ++ geom) noLong
    for n in [`Gap287.G41.Direct.projection_sep, `Gap287.G41.Direct.projection_118516,
              `Gap287.G41.Direct.tighter] do
      traceDependencies env n proj noSwitch
    for n in [`Gap287.G41.Direct.projected_plain, `Gap287.G41.Direct.full_projected,
              `Gap287.G41.Direct.edge_projected] do
      traceDependencies env n (`Gap287.G41.Direct.expansion :: proj) [`Gap287.G41.Credit.D]
    traceDependencies env `Gap287.G41.Direct.actual_by_J
      (proj ++ [`Gap287.G41.Direct.tight_rate, `Gap287.G41.Rate.Harmonic, `Gap287.G41.Main.Single,
                `Gap287.G41.Moment.prime, `Gap287.G41.Moment.longCost, `Gap287.G41.Moment.markLong,
                `Gap287.G41.Moment.cross]) noSwitch
    traceDependencies env `Gap287.G41.Direct.grouped [`Gap287.G41.Direct.middle_prime]
    for n in [`Gap287.G41.Direct.gap, `Gap287.G41.Direct.h2] do
      traceDependencies env n
        ([`Gap287.G41.Direct.full_direct, `Gap287.G41.Direct.full_projected,
          `Gap287.G41.Grouped.extractPair, `Gap287.G41.Grouped.remainder] ++ geom ++ proj ++ count)
    for n in [`Gap287.G41.Direct.corrected_projected, `Gap287.G41.Direct.corrected_edge] do
      traceDependencies env n
        [`Gap287.G41.Direct.projected_floor, `Gap287.G41.Direct.expansion]
        [`Gap287.G41.Credit.D]
    traceDependencies env `Gap287.G41.Direct.dispersion_identity [`Gap287.G41.Credit.count_identity]
    traceDependencies env `Gap287.G41.Direct.dispersion_nonneg [`Gap287.G41.Credit.atMostThree]
    let signed := [`Gap287.G41.Direct.Signed.switched, `Gap287.G41.Direct.Signed.off]
    let separateTest := [`Gap287.G41.Grouped.remainder, `Gap287.G41.Direct.B]
    for n in [`Gap287.G41.Direct.Signed.occupancy, `Gap287.G41.Direct.Signed.direct_780] do
      traceDependencies env n (`Gap287.G41.Credit.count_identity :: signed) (noLong ++ separateTest)
    traceDependencies env `Gap287.G41.Direct.Signed.projection (proj ++ signed)
      (`Gap287.G41.Credit.D :: separateTest)
    traceDependencies env `Gap287.G41.Direct.Signed.projection_with_loss
      (`Gap287.G41.Direct.projected_floor :: signed) (`Gap287.G41.Credit.D :: separateTest)
    for n in [`Gap287.G41.Direct.Signed.restricted_mass, `Gap287.G41.Direct.Signed.all_mass] do
      traceDependencies env n (`Gap287.G41.Direct.mass :: proj ++ signed) separateTest
    for n in [`Gap287.G41.Direct.Signed.by_penalty, `Gap287.G41.Direct.Signed.by_deficiency] do
      traceDependencies env n
        ([`Gap287.G41.Direct.Signed.penalty_point, `Gap287.G41.Direct.Signed.off_grouped] ++
          signed ++ geom) (noLong ++ separateTest)
    for n in [`Gap287.G41.Direct.Signed.penaltySum, `Gap287.G41.Direct.Signed.deficiency, `Gap287.G41.Direct.Signed.U₂] do
      traceDependencies env n [`Gap287.G41.Direct.inGroup, `Gap287.G41.Moment.short]
        ([`Gap287.G41.Moment.one, `Gap287.G41.Moment.count, `Gap287.G41.Credit.occupiedMass,
          `Gap287.G41.Credit.primeMass, `Gap287.G41.Direct.Signed.off] ++ noLong ++ separateTest)
    for n in [`Gap287.G41.Direct.Signed.restricted_U₂, `Gap287.G41.Direct.Signed.all_U₂] do
      traceDependencies env n
        ([`Gap287.G41.Direct.Signed.composite_floor, `Gap287.G41.Direct.Signed.U₂,
          `Gap287.G41.Direct.Signed.with_composites, `Gap287.G41.Direct.Signed.off_grouped] ++
          proj ++ signed)
        ([`Gap287.G41.Credit.D, `Gap287.G41.Direct.Signed.by_deficiency,
          `Gap287.G41.Direct.Signed.restricted_mass, `Gap287.G41.Direct.Signed.all_mass] ++ separateTest)
