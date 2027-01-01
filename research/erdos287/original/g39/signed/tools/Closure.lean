import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/- Verify the actual proof bodies reachable from a target declaration.
   We do not trust an imported axiom summary. Check each supplied declaration
   in a fresh kernel environment, accepting only the usual foundations. -/
open Lean

def allowed : List Name := [`Classical.choice, `propext, `Quot.sound]

unsafe def checkClosure (mod : Name) (targets : List Name) : IO Unit := do
  Lean.withImportModules #[{module := mod}] {} fun env => do
    let mut kept : Std.HashMap Name ConstantInfo := {}
    let mut todo := targets
    let mut count := 0
    let mut ax : List Name := []
    repeat
      let name :: rest := todo | break
      todo := rest
      if kept.contains name then continue
      let some ci := env.constants.map₁[name]? | throw <| IO.userError s!"missing {name}"
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsupported {name}"
      if ci.isAxiom then
        unless name ∈ allowed do throw <| IO.userError s!"unexpected axiom {name}"
        ax := name :: ax
      if ci.isTheorem then count := count + 1
      kept := kept.insert name ci
      for dep in ci.getUsedConstantsAsSet do
        unless kept.contains dep do todo := dep :: todo
      match ci with
      | .inductInfo val => todo := val.all ++ todo
      | .quotInfo _ => todo := `Eq :: todo
      | _ => pure ()
    IO.println s!"Closure of {targets} has {kept.size} constants including {count} theorems"
    IO.println s!"Axioms encountered: {ax}"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment 0).toKernelEnv.replay kept
    for (name, ci) in kept do
      let some replayed := checked.find? name | throw <| IO.userError s!"missing on replay {name}"
      unless ci.type == replayed.type do throw <| IO.userError s!"type change {name}"
    for target in targets do
      let some ci := checked.find? target | throw <| IO.userError "missing target"
      unless ci.isTheorem do throw <| IO.userError "target is not a theorem"
    IO.println s!"Fresh kernel replay succeeded for {targets.length} named theorems"

unsafe def main (args : List String) : IO Unit := do
  let mod :: target :: rest := args | throw <| IO.userError "Expected module and declaration"
  initSearchPath (← findSysroot)
  checkClosure mod.toName ((target :: rest).map String.toName)
