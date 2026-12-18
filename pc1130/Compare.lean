import Lean

/- Compare the two compiled modules in separate environments. No importing
   Challenge into Solution. Expr BEq ignores binder names and annotations. Print only a count and a success indication. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let before ← importModules #[{module := `Challenge}] {}
  let after ← importModules #[{module := `Solution}] {}
  let some idx := before.getModuleIdx? `Challenge | throw (IO.userError "missing input")
  let some dst := after.getModuleIdx? `Solution | throw (IO.userError "missing solution")
  if (after.getModuleIdx? `Challenge).isSome then
    throw (IO.userError "unexpected challenge import")
  let mut defs := 0
  let mut helpers := 0
  let mut targets := 0
  for old in before.header.moduleData[idx.toNat]!.constants do
    if old.name == `stability_of_fermi_mixture || (`PC001130).isPrefixOf old.name then
      let some new := after.find? old.name | throw (IO.userError "missing declaration")
      unless after.getModuleIdxFor? new.name == some dst &&
             old.levelParams == new.levelParams && old.type == new.type do
        throw (IO.userError "origin, universe parameters or type changed")
      match old, new with
      | .defnInfo a, .defnInfo b =>
        unless a.value == b.value do
          throw (IO.userError "definition body changed")
        defs := defs + 1
      | .thmInfo a, .thmInfo b =>
        if b.value.hasSorry then throw (IO.userError "placeholder")
        if old.name == `stability_of_fermi_mixture then
          targets := targets + 1
        else
          unless a.value == b.value do throw (IO.userError "auxiliary proof changed")
          helpers := helpers + 1
      | _, _ => throw (IO.userError "unexpected declaration kind")
  unless defs == 14 && helpers == 3 && targets == 1 do
    throw (IO.userError s!"unexpected counts {defs}, {helpers}, {targets}")
  IO.println s!"Alpha comparison passed for {defs} definitions, {helpers} auxiliary proofs and {targets} target type."
