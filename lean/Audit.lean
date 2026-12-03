import RobustMDP
import Lean.Replay
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean` after the build. Audit declarations
by their module of origin, including private theorems and generated helpers.
Replay the project's proof terms together into an environment containing
only the pinned mathlib and its dependencies. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut theoremCount := 0
  let mut used : NameSet := {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`RobustMDP).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    project := project.insert name info
    match info with
    | .thmInfo _ => theoremCount := theoremCount + 1
    | .axiomInfo _ => throwError "Project axiom {name}"
    | _ => pure ()
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
      used := used.insert ax
  if theoremCount == 0 then throwError "No project theorems found"
  let base ← importModules #[{ module := `Mathlib }] {}
  let _ ← base.replay project
  logInfo m!"Replayed {project.size} project declarations, including {theoremCount} theorem declarations. Axioms: {used.toList}."
