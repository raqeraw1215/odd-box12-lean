import Lean.Replay
import Lean.Util.Path

/-!
After `lake build`, run `lake env lean --run scripts/Replay.lean` from the project root.

Read our non-module-system .oleans as data. Import only their external dependencies
into a fresh environment, then feed each module's declarations to the Lean 4.24
kernel using Lean.Environment.replay. Dependencies (including Mathlib) are trusted
imports and are not themselves replayed. Run Audit.lean for the separate axiom audit.
-/

open Lean

private def orderedModules : Array Name :=
  #[`OddBox12.Basic, `OddBox12.Order, `OddBox12.Graph, `OddBox12.Layer,
    `OddBox12.Chain, `OddBox12.Gap, `OddBox12.Construct, `OddBox12.Codes, `OddBox12]

private def goalName : Name := `OddBox12.odd_box12_penultimate

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut data : Array (Name × ModuleData) := #[]
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  for mod in orderedModules do
    let (md, _) ← readModuleData (← findOLean mod)
    if md.isModule || md.constants.isEmpty || seen.contains mod then
      throw <| IO.userError s!"Unexpected, empty or duplicate module {mod}"
    for imp in md.imports do
      if (`OddBox12).isPrefixOf imp.module then
        unless seen.contains imp.module do
          throw <| IO.userError s!"Unreplayed project dependency {imp.module} of {mod}"
      else if !deps.contains imp then
        deps := deps.push imp
    seen := seen.insert mod
    data := data.push (mod, md)
  let mut env ← importModules deps {} (trustLevel := 0)
  for mod in env.header.moduleNames do
    if (`OddBox12).isPrefixOf mod then
      throw <| IO.userError s!"Cannot replay into a base containing {mod}"
  if (env.find? goalName).isSome then
    throw <| IO.userError s!"The base already contains {goalName}"
  IO.println s!"Lean {Lean.versionString}, external base without OddBox12, trust level {env.header.trustLevel}"
  let mut total := 0
  let mut shared := 0
  let mut verified : NameSet := {}
  for (mod, md) in data do
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial || ci matches .axiomInfo _ then
        throw <| IO.userError s!"Ineligible declaration {ci.name} in {mod}"
      if let some old := env.find? ci.name then
        -- Separate modules can generate the same equational theorem on demand.
        -- Insist on complete theorem equality (including its proof) with a replayed result.
        let (.thmInfo l, .thmInfo r) := (old, ci)
          | throw <| IO.userError s!"Unexpected duplicate declaration {ci.name}"
        unless verified.contains ci.name && l == r do
          throw <| IO.userError s!"Theorem conflict at {ci.name}"
        IO.println s!"  shared theorem {ci.name} in {mod} matches earlier replay"
        shared := shared + 1
      else
        if fresh.contains ci.name then
          throw <| IO.userError s!"Duplicate declaration in {mod}: {ci.name}"
        fresh := fresh.insert ci.name ci
    if fresh.isEmpty then throw <| IO.userError s!"No new declarations for {mod}"
    IO.println s!"replaying {mod} ({fresh.size} fresh declarations)"
    env ← env.replay fresh
    for ci in md.constants do
      let some actual := env.find? ci.name
        | throw <| IO.userError s!"Missing after replay: {ci.name}"
      unless actual.type == ci.type do
        throw <| IO.userError s!"Type mismatch after replay: {ci.name}"
      verified := verified.insert ci.name
    total := total + fresh.size
  let some (.thmInfo _) := env.find? goalName
    | throw <| IO.userError s!"Missing theorem after replay: {goalName}"
  IO.println s!"Confirmed {goalName} in the replayed environment."
  IO.println s!"Repeated copies of already verified theorems: {shared}."
  IO.println s!"Kernel replay succeeded for {total} fresh declarations in {data.size} project modules."

