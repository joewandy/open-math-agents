import Lean.CoreM
import Lean.Util.FoldConsts

/- Check the declaration graph of each conditional result. The ordinary
Lean checker compiled all the new sources before this read-only walk.
This diagnostic does not replay the entire imported Mathlib kernel. -/
open Lean

def required : List Name :=
  [`Gap287.G41.Reservation.conductorRadical, `Gap287.G41.Reservation.largeFactor,
   `Gap287.G41.Reservation.filter_mean, `Gap287.G41.Reservation.single, `Gap287.G41.Reservation.weighted,
   `Gap287.G41.Reservation.mean, `Gap287.G41.Reservation.divisor_moment,
   `Gap287.G41.BV.unit, `Gap287.G41.Endpoint.powers,
   `Gap287.G41.Marked.transfer, `Gap287.G41.Scalars.single,
   `Gap287.G41.Pairs.distinct, `Gap287.G41.Pairs.partition, `Gap287.G41.Pairs.combine,
   `Gap287.G41.Grouped.budget, `Gap287.G41.Moment.Arc.separated,
   `Gap287.G41.Progression.harmonics]

def rejected : List Name :=
  [`Gap287.G41.Loaded.single, `Gap287.G41.PrimeReturn.single,
   `Gap287.G41.BV.Input, `Gap287.G41.Endpoint.Input, `Gap287.KimSarnak,
   `Gap287.G41.ClassicalTransfer.physical_power, `Gap287.Signed.complete_classical,
   `Gap287.G41.Moment.Pairs, `sorryAx]

unsafe def traceDependencies (env : Environment) (start : Name) : IO Unit := do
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
  for n in required do
    unless seen.contains n do throw <| IO.userError s!"{start} did not use {n}"
  for n in rejected do
    if seen.contains n then throw <| IO.userError s!"{start} used {n}"
  IO.println s!"Passed {start}, {seen.size} constants, axioms {axes}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `ReserveGroups}] {} fun env => do
    for m in env.header.moduleNames do
      if m.getRoot == `Erdos287 || m == `G41Loaded then
        throw <| IO.userError s!"unexpected imported module {m}"
    IO.println s!"Imported {env.header.moduleNames.size} modules, no Erdos287 or G41Loaded"
    IO.println s!"Required {required}"
    IO.println s!"Rejected {rejected}"
    for n in [`Gap287.G41.Reservation.conditionalGap, `Gap287.G41.Reservation.conditionalH2] do
      traceDependencies env n
