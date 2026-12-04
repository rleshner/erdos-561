module

public meta import Lean

public meta section

open Lean Elab Command

/-- Check every declaration in the modules explicitly loaded with `import all`.
This includes private declarations, independently of the final theorem's dependency cone. -/
elab "#audit_project_axioms" : command => do
  let env := (← getEnv).setExporting false
  let modules := env.header.imports.filter (·.importAll) |>.map (·.module)
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut sawMain := false
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless modules.contains env.allImportedModuleNames[index.toNat]! do continue
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError m!"{name} depends on disallowed axioms: {unexpected.toList}"
    checked := checked + 1
    if name == `Erdos561.erdos_561 then
      sawMain := true
      logInfo m!"{name} depends on {axioms.toList}"
  unless sawMain do throwError "The audit did not find Erdos561.erdos_561"
  logInfo m!"Checked {checked} declarations across {modules.size} modules."
