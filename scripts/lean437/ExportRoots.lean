import Lean

/-!
Enumerate the project constants for external verification. Record raw
name components as well as the spelling that lean4export will read.
Reject an ambiguous spelling. The root module is supplied on the
command line so this works on the small and complete builds.
-/
open Lean

def nameComponents : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameComponents p).push (.str s)
  | .num p i => (nameComponents p).push (toJson i)

def main (args : List String) : IO Unit := do
  let [m] := args | throw <| IO.userError "expected one module"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := m.toName}] {} 0
  let mut seen : NameSet := {}
  for name in env.header.moduleNames, md in env.header.moduleData do
    if !(Name.mkSimple "Stability").isPrefixOf name then continue
    for ci in md.constants do
      let n := ci.name
      if ci matches .axiomInfo _ then throw <| IO.userError s!"local axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless n.toString.endsWith "._unsafe_rec" || n.toString.endsWith "._impl" do throw <| IO.userError s!"unsafe {n}"
        continue
      if seen.contains n then continue
      seen := seen.insert n
      let spell := n.toString
      unless Syntax.decodeNameLit ("`" ++ spell) == some n do
        throw <| IO.userError s!"ambiguous export name {n}"
      let entry := Json.mkObj [("name", .arr (nameComponents n)), ("module", toJson name.toString),
        ("cli", .str spell), ("theorem", toJson (ci matches .thmInfo _))]
      IO.println entry.compress
  if seen.isEmpty then throw <| IO.userError "no project declarations found"
