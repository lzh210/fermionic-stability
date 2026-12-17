import Lean
import Lean.Util.CollectAxioms

/-!
Read the compiled declarations as data. Use the same visitor as
#print axioms on a single union of roots as well as on each milestone.
No knowledge of the tactic script or of the order of the files is needed.
-/
open Lean

structure Census where
  localNames : NameSet := {}
  localTheorems : NameSet := {}
  modules : NameMap Name := {}
  heavy : NameSet := {}
  light : NameSet := {}
  ignored : NameSet := {}

def projectCensus (env : Environment) : IO Census := do
  let mut c : Census := {}
  for name in env.header.moduleNames, md in env.header.moduleData do
    unless (Name.mkSimple "Stability").isPrefixOf name do continue
    for ci in md.constants do
      let n := ci.name
      if ci.isUnsafe || ci.isPartial then
        unless n.toString.endsWith "._unsafe_rec" do throw <| IO.userError s!"Unsafe declaration {n}"
        c := {c with ignored := c.ignored.insert n}
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Unexpected axiom {n}"
      c := {c with localNames := c.localNames.insert n, modules := c.modules.insert n name}
      if ci matches .thmInfo _ then
        c := {c with localTheorems := c.localTheorems.insert n}
        if n.getPrefix == `Stability && n.toString.startsWith "Stability.cell_heavy_" then
          c := {c with heavy := c.heavy.insert n}
        if n.getPrefix == `Stability && n.toString.startsWith "Stability.cell_light_" then
          c := {c with light := c.light.insert n}
  unless c.heavy.toList.length = 150 && c.light.toList.length = 445 do
    throw <| IO.userError s!"Unexpected number of numerical cells {c.heavy.toList.length}+{c.light.toList.length}"
  return c

def runVisitor (env : Environment) (roots : Array Name) : CollectAxioms.State :=
  ((roots.forM CollectAxioms.collect).run env).run {} |>.2

def dependencyReport (env : Environment) (c : Census) (label : String)
    (roots : Array Name) (nh nl : Nat) (required : List Name) : IO Unit := do
  for n in roots do
    unless c.localNames.contains n do throw <| IO.userError s!"Missing root {n}"
  let visit := runVisitor env roots
  let mut modules : NameSet := {}
  let mut num := 0
  let mut thms := 0
  let mut heavy := 0
  let mut light := 0
  for n in visit.visited do
    unless (env.checked.get.find? n).isSome do throw <| IO.userError s!"Unresolved dependency {n}"
    if c.ignored.contains n then throw <| IO.userError s!"Dependency on compiler implementation {n}"
    if c.localNames.contains n then
      num := num + 1
      if c.localTheorems.contains n then thms := thms + 1
      if c.heavy.contains n then heavy := heavy + 1
      if c.light.contains n then light := light + 1
      modules := modules.insert (c.modules.find? n).get!
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in visit.axioms do
    unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n} in {label}"
  IO.println s!"{label}    {modules.toList.length} project modules, {num} local constants ({thms} theorems), cells {heavy}+{light}"
  IO.println s!"  axioms {visit.axioms.toList}"
  unless heavy = nh && light = nl do throw <| IO.userError s!"Unexpected cell coverage in {label}"
  for n in required do
    unless visit.visited.contains n do throw <| IO.userError s!"Missing dependency {n} in {label}"
  if !required.isEmpty then IO.println s!"  contains {required}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← match args with
    | [] => pure `Stability
    | ["--physical"] => pure `Stability.ModelClosure
    | _ => throw <| IO.userError "expected no arguments or --physical"
  let env ← importModules #[{module := root}] {} 0
  let c ← projectCensus env
  IO.println s!"Lean {Lean.versionString}. Transitive dependencies of compiled types and values."
  IO.println s!"Excluded {c.ignored.toList.length} compiler ._unsafe_rec declarations."
  dependencyReport env c "All project declarations" c.localNames.toList.toArray 150 445 []
  let inspect := fun (n : Name) => dependencyReport env c n.toString #[n]
  inspect `Stability.audited_threshold 150 445
    [`Contact.WellDefined, `Contact.Threshold, `Contact.stable, `Contact.collapse,
     `Contact.form4, `Contact.form3, `Stability.contact_well_defined, `Stability.contact_threshold,
     `Stability.contact_four_iff, `Stability.contact_three_iff,
     `Stability.source_score, `Stability.ms_form_scale, `Stability.cdf_form_equality,
     `Stability.critical_ratio_unique, `Stability.critical_ratio_bracket,
     `Stability.heavy_rectangle, `Stability.light_rectangle, `Stability.outside_critical_interval]
  inspect `Stability.audited_physical_result 150 445
    [`Stability.audited_threshold, `Stability.contact_closure, `Contact.ClosureAtThreshold,
     `Contact.closable, `Contact.completed, `Contact.associated, `Contact.realizes,
     `Stability.source_operator_graph, `Stability.source_form_complete, `Stability.source_closable,
     `Stability.units_form_selfadjoint, `Stability.form_map_injective,
     `Stability.contact_completed_shift, `Stability.trioParticleCore, `Stability.particleCore]
  inspect `Stability.heavy_rectangle 150 0 [`Stability.heavy_grid_ok, `Stability.endpoint_integral]
  inspect `Stability.light_rectangle 0 445 [`Stability.light_grid_ok, `Stability.endpoint_integral]
  inspect `Stability.outside_critical_interval 0 0 []
  if root == `Stability.ModelClosure then
    IO.println "Dependency audit passed."
    return
  inspect `Stability.verified_trio_threshold 0 0 []
  inspect `Stability.verified_threshold 150 445
    [`Stability.sharp_threshold, `Stability.critical_ratio_bracket, `Stability.critical_ratio_unique,
     `Stability.heavy_rectangle, `Stability.light_rectangle, `Stability.outside_critical_interval,
     `Stability.center_form_integral, `Stability.separation_threshold, `Stability.weighted_kernel_action,
     `Stability.labT, `Stability.fullForm]
  inspect `Stability.moser_seiringer_threshold 150 445
    [`Stability.msForm, `Stability.msT, `Stability.msG, `Stability.sharp_threshold]
  inspect `Stability.original_forms_heavy 150 445
    [`Stability.msForm, `Stability.cdf_stable_iff]
  inspect `Stability.verified_joint_threshold 150 445 []
  inspect `Stability.verified_operator_threshold 150 445 []
  inspect `Stability.stm_selfadjoint 150 445 []
  inspect `Stability.verified_particle_spectrum 150 445 []
  inspect `Stability.verified_dimer_results 150 445 []
  inspect `Stability.verified_source_operator 150 445 [`Stability.msForm, `Stability.ms_pure_unbounded, `Stability.ms_operator_graph]
  inspect `Stability.verified_source_comparison 150 445 [`Stability.cdfForm, `Stability.msForm, `Stability.original_operators_heavy]
  inspect `Stability.verified_critical_poles 150 445 [`Stability.labT, `Stability.heavy_first_moment, `Stability.trimer_pole_admissible]
  inspect `Stability.verified_particle_domains 150 445 [`Stability.closed_charge_order, `Stability.closed_coords_unique_all, `Stability.closed_energy_affine]
  inspect `Stability.verified_domain_intersections 150 445 [`Stability.closed_pair_transfer, `Stability.interior_particle_le, `Stability.pair_transfer]
  inspect `Stability.closed_energy_mixture_iff 150 445 [`Stability.physical_domain_intersection, `Stability.closed_energy_affine]
  inspect `Stability.verified_trimer_operators 150 445 [`Stability.stm_domain_iff, `Stability.full_pole_cancellation, `Stability.boundary_species]
  inspect `Stability.verified_operator_domains 150 445 [`Stability.singularDomainMap, `Stability.minimal_graph]
  inspect `Stability.defect_beyond_charges 0 0 [`Stability.defect_strict]
  IO.println "Dependency audit passed."

