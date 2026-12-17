import Lean.Replay
import Lean.Util.Path

/-!
After building Stability, run 'lake env lean --run Replay.lean'.
Or run 'lake env lean --run Replay.lean Stability.ModelWellDefined Stability.audited_threshold'
to check the threshold subproject. Read the .olean files as data. Start a separate environment with no
project modules, and resubmit every project declaration to the kernel
in import order. No project tactics are executed during this step.
-/
open Lean

def isLocalModule (n : Name) : Bool := (Name.mkSimple "Stability").isPrefixOf n

def goalsToCheck : List Name :=
  [`Stability.audited_source_model, `Stability.audited_physical_result,
   `Stability.verified_threshold, `Stability.heavy_rectangle, `Stability.light_rectangle]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (root, goals) ← match args with
    | [] => pure (`Stability, goalsToCheck)
    | m :: g :: gs => pure (m.toName, (g :: gs).map String.toName)
    | _ => throw <| IO.userError "supply both a root module and at least one target"
  unless isLocalModule root do throw <| IO.userError s!"Unexpected root {root}"
  let data ← importModules #[{module := root}] {} 0
  -- The async constant table uses names stripped of module-private prefixes.
  let mut seen : NameMap Name := {}
  for name in data.header.moduleNames, md in data.header.moduleData do
    if !isLocalModule name then continue
    for ci in md.constants do
      let k := privateToUserName ci.name
      if let some n := seen.find? k then
        if n != ci.name then throw <| IO.userError s!"Private name collision {ci.name} and {n}"
      seen := seen.insert k ci.name
  let mut imports : Array Import := #[]
  for name in data.header.moduleNames, md in data.header.moduleData do
    if !isLocalModule name then continue
    for imp in md.imports do
      if !isLocalModule imp.module && !imports.any (·.module == imp.module) then
        imports := imports.push imp
  let base ← importModules imports {} 0
  if base.header.moduleNames.any isLocalModule then
    throw <| IO.userError "Project module in replay base"
  IO.println s!"Lean {Lean.versionString}. External base contains {base.header.modules.size} modules."
  let mut env := base
  let mut generated : NameSet := {}
  let mut realized := 0
  let mut modules := 0
  let mut checked := 0
  let mut declarations : NameSet := {}
  for name in data.header.moduleNames, md in data.header.moduleData do
    if !isLocalModule name then continue
    modules := modules + 1
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      let n := ci.name
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Local axiom {n}"
      if (ci.isUnsafe || ci.isPartial) && n.toString.endsWith "._unsafe_rec" then
        generated := generated.insert n
        continue
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial {n}"
      if let some other := env.find? n then
        -- Lean may realize the same congruence theorem in several modules.
        unless (ci matches .thmInfo _) && (other matches .thmInfo _) &&
            ci.type == other.type && ci.levelParams == other.levelParams do
          throw <| IO.userError s!"Shadowed {n}"
        realized := realized + 1
        continue
      if batch.contains n then throw <| IO.userError s!"Repeated name {n} in {name}"
      batch := batch.insert n ci
    env ← Environment.replay batch env
    for (n, _) in batch do
      unless env.contains n do throw <| IO.userError s!"Replay missed {n}"
      declarations := declarations.insert n
    checked := checked + batch.size
    IO.println s!"Checked {name} ({batch.size} new declarations)."
    (← IO.getStdout).flush
  for n in goals do
    unless declarations.contains n do throw <| IO.userError s!"Target not replayed {n}"
    IO.println s!"Verified {n}."
  IO.println s!"Reused {realized} previously available theorem statements with identical types."
  IO.println s!"Omitted {generated.toList.length} compiler-only ._unsafe_rec implementations."
  IO.println s!"Kernel replay succeeded for {checked} declarations in {modules} project modules."
