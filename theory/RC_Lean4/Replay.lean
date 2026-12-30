import Lean
import Lean.Replay
/-!
Recheck each module in a fresh environment with precisely its declared imports.
Replaying all modules as a single new module would collide on local names of
private match splitters, which Lean generates separately in different modules.
This verification program is not imported by any proof.
-/
open Lean

def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

def checkModule (m : Name) (data : ModuleData) : IO (Array Name × Array Name × Nat) := do
  let fresh ← importModules data.imports {} 0
  if fresh.header.trustLevel != 0 then throw <| IO.userError "Unexpected trust level"
  let mut todo : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  let mut auxiliary := 0
  for c in data.constants do
    if c.isAxiom && !c.isUnsafe then throw <| IO.userError s!"Project axiom {c.name}"
    if c.isTheorem then
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unchecked theorem {c.name}"
      thms := thms.push c.name
    if c.isUnsafe || c.isPartial then
      auxiliary := auxiliary + 1
    else
      if (fresh.toKernelEnv.find? c.name).isSome || todo.contains c.name then
        throw <| IO.userError s!"Unexpected duplicate: {c.name}"
      todo := todo.insert c.name c
  let replayed ← Lean.Environment.replay todo fresh
  for (n,_) in todo.toList do
    unless (replayed.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"Missing declaration: {n}"
  IO.println s!"MODULE_OK {m} trust=0 checked={todo.size} theorem_decls={thms.size} excluded_compiler_aux={auxiliary}"
  let mut axState : Lean.CollectAxioms.State := {}
  for n in thms.qsort (fun x y => x.toString < y.toString) do
    let (_, s) := ((Lean.CollectAxioms.collect n).run replayed).run axState
    axState := s
    for ax in s.axioms do
      unless permitted.contains ax do throw <| IO.userError s!"Rejected dependency: {n} uses {ax}"
    IO.println s!"KERNEL_OK {n}"
  return (thms, axState.axioms, todo.size)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [arg] := args | throw <| IO.userError "Expected one module name"
  let m := arg.toName
  let (data, _) ← readModuleData (← findOLean m)
  let (_, axs, _) ← checkModule m data
  for ax in axs do
    IO.println s!"USES {ax}"
  IO.println s!"DONE {m}"
