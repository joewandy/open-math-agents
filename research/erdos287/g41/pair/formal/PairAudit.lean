import Lean.CoreM
import Lean.Util.FoldConsts

/- Adapted from DirectAudit.lean. Check the declaration graph of each conditional result. The ordinary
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

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `PairGain}] {} fun env => do
    for m in env.header.moduleNames do
      if m.getRoot == `Erdos287 || m == `G41Loaded then
        throw <| IO.userError s!"unexpected imported module {m}"
    IO.println s!"Imported {env.header.moduleNames.size} modules, no Erdos287 or G41Loaded"
    IO.println s!"Rejected {rejected}"
    let clean := [`Gap287.G41.Moment.one, `Gap287.G41.Moment.count, `Gap287.G41.Moment.long,
      `Gap287.G41.Credit.primeMass, `Gap287.G41.Credit.D,
      `Gap287.G41.Direct.Signed.off, `Gap287.G41.Direct.Projection]
    let pair := [`Gap287.G41.Direct.Pair.cross, `Gap287.G41.Moment.short, `Gap287.G41.Moment.labelSet]
    IO.println s!"Pair identities and scores also reject {clean}"
    for n in [`Gap287.G41.Direct.Pair.W, `Gap287.G41.Direct.Pair.Target,
              `Gap287.G41.Direct.Pair.RateGoal, `Gap287.G41.Direct.Pair.symmetric,
              `Gap287.G41.Direct.Pair.signed, `Gap287.G41.Direct.Pair.signed_symm,
              `Gap287.G41.Direct.Pair.second] do
      traceDependencies env n pair clean
    traceDependencies env `Gap287.G41.Direct.Pair.lengths
      ([`Gap287.G41.Direct.Pair.eligible, `Gap287.G41.Direct.Pair.slot,
        `Gap287.G41.Direct.Pair.symmetric, `Gap287.G41.Direct.Pair.F23] ++ pair) clean
    traceDependencies env `Gap287.G41.Direct.Pair.common
      [`Gap287.G41.Forms.eqn, `Gap287.G41.Forms.mem, `Gap287.G41.Main.Data.test]
    traceDependencies env `Gap287.G41.Direct.Pair.support
      [`Gap287.G41.Direct.Pair.value, `Gap287.G41.Direct.Pair.eligible] clean
    traceDependencies env `Gap287.G41.Direct.Pair.target_from_floor
      [`Gap287.G41.Direct.Pair.Target, `Gap287.G41.Credit.primeMass]
      [`Gap287.G41.Direct.Pair.RateGoal]
    let scale := [`Gap287.G41.Direct.Pair.Target, `Gap287.G41.Direct.Pair.rate_of_target]
    let viaRate := [`Gap287.G41.Direct.Pair.RateGoal, `Gap287.G41.Direct.Pair.second,
      `Gap287.G41.Direct.Pair.second_of_rate, `Gap287.G41.Direct.Signed.restricted_U₂,
      `Gap287.G41.Direct.Signed.composite_floor, `Gap287.G41.Direct.Signed.switched,
      `Gap287.G41.Direct.flexible] ++ pair
    traceDependencies env `Gap287.G41.Direct.Pair.separate_rate viaRate scale
    traceDependencies env `Gap287.G41.Direct.Pair.separate_target (scale ++ viaRate)
    let actual := [`Gap287.G41.Direct.Pair.test, `Gap287.G41.Direct.Pair.F23,
      `Gap287.G41.Direct.actual_rate, `Gap287.G41.Direct.actual_moments,
      `Gap287.G41.Main.Single, `Gap287.G41.Main.H, `Gap287.G41.Grouped.extractPair] ++ viaRate
    traceDependencies env `Gap287.G41.Direct.Pair.gap_rate actual (`Gap287.G41.Direct.Pair.hit_upper :: scale)
    traceDependencies env `Gap287.G41.Direct.Pair.gap_target ((`Gap287.G41.Direct.Pair.hit_upper :: scale) ++ actual)
    let extraGain := [`Gap287.G41.Direct.Pair.gain, `Gap287.G41.Direct.Pair.gain_identity]
    let gainChain := [`Gap287.G41.Direct.Pair.square_identity,
      `Gap287.G41.Direct.Pair.strengthened_floor, `Gap287.G41.Direct.Pair.under_failure,
      `Gap287.G41.Direct.Signed.with_composites, `Gap287.G41.Direct.Pair.second,
      `Gap287.G41.Direct.flexible] ++ pair
    let noEarlier := [`Gap287.G41.Direct.Signed.restricted_U₂, `Gap287.G41.Direct.Pair.RateGoal,
      `Gap287.G41.Direct.Pair.Target]
    traceDependencies env `Gap287.G41.Direct.Pair.gain_of_moments
      (`Gap287.G41.Direct.Pair.GainMoments :: extraGain) noEarlier
    traceDependencies env `Gap287.G41.Direct.Pair.gain_rate gainChain
      (`Gap287.G41.Direct.Pair.improved_rate_of_ratio :: noEarlier)
    traceDependencies env `Gap287.G41.Direct.Pair.gain_ratio
      (`Gap287.G41.Direct.Pair.improved_rate_of_ratio :: gainChain) noEarlier
    for n in [`Gap287.G41.Direct.Pair.gap_gain_rate, `Gap287.G41.Direct.Pair.gap_gain_ratio] do
      traceDependencies env n
        ([`Gap287.G41.Direct.Pair.gain_of_moments, `Gap287.G41.Direct.Pair.hit_upper,
          `Gap287.G41.Direct.Pair.F23, `Gap287.G41.Direct.actual_moments,
          `Gap287.G41.Grouped.extractPair] ++ gainChain ++ extraGain) noEarlier
