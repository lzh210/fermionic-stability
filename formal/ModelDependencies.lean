import DependencyAudit

/-!
Transitive checks on the extended physical model. First compile
DependencyAudit.lean to an object file on LEAN_PATH. No project proof
is imported as code by this script.
-/
open Lean

def checkModelDependencies : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Stability.TensorAudit}] {} 0
  let c ← projectCensus env
  IO.println s!"Lean {Lean.versionString}. Dependencies of the position and tensor model."
  IO.println s!"Excluded {c.ignored.toList.length} compiler ._unsafe_rec declarations."
  dependencyReport env c "All project declarations" c.localNames.toList.toArray 150 445 []
  let inspect := fun (n : Name) => dependencyReport env c n.toString #[n]
  inspect `Stability.audited_source_model 150 445
    [`Stability.audited_position, `Stability.audited_physical_result, `Stability.audited_threshold,
     `Contact.WellDefined, `Contact.Threshold, `Contact.ClosureAtThreshold,
     `Contact.FourierEquivalence, `Contact.TensorEquivalence, `Contact.stable, `Contact.lower,
     `Contact.collapse, `Contact.form4, `Contact.form3, `Contact.energy4, `Contact.energy3,
     `Contact.position4, `Contact.position3, `Contact.completed, `Contact.associated,
     `Contact.realizes, `Contact.simpleTensor, `Contact.tensorSpace,
     `Stability.contact_well_defined, `Stability.contact_threshold, `Stability.contact_closure,
     `Stability.contact_tensors, `Stability.contact_fourier, `Stability.source_score,
     `Stability.ms_form_scale, `Stability.cdf_form_equality, `Stability.critical_ratio_unique,
     `Stability.critical_ratio_bracket, `Stability.heavy_rectangle, `Stability.light_rectangle,
     `Stability.outside_critical_interval, `Stability.contact_completed_shift,
     `Stability.units_form_selfadjoint, `Stability.form_map_injective,
     `Stability.source_operator_graph, `Stability.source_form_complete, `Stability.source_closable]
  inspect `Stability.contact_fourier 0 0
    [`Stability.position_four_iff, `Stability.position_three_iff, `Stability.position_regular_anti,
     `Stability.position_equivalent, `Stability.position_completed, `Stability.chart_fourier,
     `Stability.chart_swap, `Stability.split_axes_volume, `Stability.angular_fourier_exists,
     `Stability.unitary_l2_fourier, `Stability.schwartz_plancherel, `Stability.schwartz_into_dense]
  inspect `Stability.contact_tensors 0 0
    [`Stability.tensor_model, `Stability.tensor_fourier, `Stability.tensor_anti_total,
     `Stability.tensor_span_all, `Stability.tensor_span_sector, `Stability.tensor_total,
     `Stability.tensor_pair_inner, `Stability.bessel_coordinates, `Stability.bessel_onto]
  IO.println "Model dependency audit passed."

#eval checkModelDependencies
