import Lean.CoreM
import Lean.Util.FoldConsts

/- A separate dependency test. The initial target must itself reach the
specific cancellation estimates. Other roots of the kernel audit do
not participate. Never use this test in place of kernel replay. -/
open Lean

def prerequisites : List Name :=
  [`Gap287.G41.Slot.Grouping.both,
   `Gap287.G41.Slot.Grouping.directCase,
   `Gap287.G41.Slot.Grouping.reverseCase,
   `Gap287.G41.Slot.Grouping.smoothGroup,
   `Gap287.G41.Slot.Grouping.signedGroup,
   `Gap287.G41.Detector.Chart.signed_rows,
   `Gap287.G41.ClassicalTransfer.physical_power,
   `Gap287.Signed.complete_classical]

def excluded : List Name :=
  [`Gap287.KimSarnak,
   `Gap287.Signed.complete_averaged,
   `Erdos287.ClassicalDI.SharedShort.HB.tailStatement_M0,
   `Erdos287.ClassicalDI.erdos_287_large,
   `Erdos287.ClassicalDI.tailStatement,
   `Erdos287.erdos_287_large,
   `sorryAx]

unsafe def walk (env : Environment) (start : Name) : IO Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [start]
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    let some ci := env.constants.map₁[name]? | throw <| IO.userError s!"missing {name}"
    seen := seen.insert name
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := dep :: todo
    match ci with
    | .inductInfo val => todo := val.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | _ => pure ()
  for n in prerequisites do
    unless seen.contains n do throw <| IO.userError s!"{start} did not use {n}"
  for n in excluded do
    if seen.contains n then throw <| IO.userError s!"{start} used {n}"
  let nz := seen.contains `Erdos287.LFunction_ne_zero_of_seven_eighths_lt_re
  IO.println s!"Passed {start} on its own, {seen.size} constants, uses nonvanishing theorem {nz}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `G41ClosedReadout}] {} fun env => do
    IO.println s!"Required {prerequisites}"
    IO.println s!"Excluded {excluded}"
    for n in [`Gap287.G41.Closed.tails, `Gap287.G41.Readout.ordered,
        `Gap287.G41.Closed.at8200, `Gap287.G41.Closed.receipt] do
      walk env n
