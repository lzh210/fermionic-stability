import Stability.Hamiltonian

/-! The sharp stability interval, the closed form, and the associated
Hamiltonian. Uniqueness is with respect to the specified variational graph. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

structure RepresentsClosure (P : LabPoint) (ν : ℝ) (A : ParticleOperator) : Prop where
  graph : FriedrichsGraph P ν A
  selfadjoint : IsSelfAdjoint A
  closed : A.IsClosed
  dense : Dense (A.domain : Set FermionSpace)
  value : ∀ x : A.domain,
    ClosedEnergy P ν (x:FermionSpace) (⟪A x,(x:FermionSpace)⟫).re
  bounds : ∀ b, OperatorLower A b ↔ BoundAt P ν b
  lower : OperatorLower A (-2500*(max 0 (-ν))^2)

theorem represents_closure {P : LabPoint} {ν : ℝ} (h : Stable P ν) :
    RepresentsClosure P ν (hamiltonian h) :=
  ⟨hamiltonian_graph h,hamiltonian_selfadjoint h,hamiltonian_closed h,hamiltonian_dense h,
    hamiltonian_energy h,hamiltonian_lower_iff h,hamiltonian_lower h⟩

theorem operator_exists_iff (P : LabPoint) (ν : ℝ) :
    (∃! A, RepresentsClosure P ν A) ↔ Stable P ν := by
  constructor
  · rintro ⟨_,h,_⟩
    exact friedrichs_implies_stable h.graph
  intro h
  exact ⟨_,represents_closure h,
    fun _ k => friedrichs_graph_unique k.graph (hamiltonian_graph h)⟩

theorem operator_iff_trimers (P : LabPoint) (ν : ℝ) :
    (∃! A, RepresentsClosure P ν A) ↔ TrimerTest P.a ∧ TrimerTest (1-P.a) :=
  (operator_exists_iff P ν).trans (stability_iff_trimers P ν)

/-- A semibounded extension relation is impossible outside the interval,
even if no regularity or completeness is imposed on the extension. -/
theorem no_lower_extension {α : ℝ} (h : CriticalRatio α) (P : LabPoint) (ν : ℝ)
    (hout : P.a/(1-P.a) ∉ Icc (1/α) α) (E : FermionSpace → ℝ → Prop)
    (he : ∀ x u, Admissible P (waveOf x) u → E x (fullForm P ν (waveOf x) u)) (b : ℝ) :
    ∃ x c, E x c ∧ ‖x‖ = 1 ∧ c < b := by
  obtain ⟨φ,u,hf,ha,hn,hl⟩ := (sharp_threshold h P ν).2.2 hout b
  obtain ⟨x,hx⟩ := as_fermion (fermionic_ae hf) ha.measurable ha.finite
  have hv := admissible_wave hx ha
  refine ⟨x,_,he x u hv,?_,(full_unique ν hv ha hx).trans_lt hl⟩
  rw [← Real.sqrt_sq (norm_nonneg x),wave_norm,norm_congr_ae hx,hn,Real.sqrt_one]

theorem verified_operator_threshold :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β = α) ∧
    13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (P : LabPoint) (ν : ℝ),
      (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
      ((∃! A, RepresentsClosure P ν A) ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
      (P.a/(1-P.a) ∈ Icc (1/α) α →
        ParticleClosable P ν ∧ ChargeClosable P ∧
        (∀ x e, ClosedEnergy P ν x e → -2500*(max 0 (-ν))^2*‖x‖^2 ≤ e)) ∧
      (P.a/(1-P.a) ∉ Icc (1/α) α → Unbounded P ν) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  refine ⟨α,h,hu,hl,hr,fun P ν => ?_⟩
  obtain ⟨hs,hb,hc⟩ := sharp_threshold h P ν
  exact ⟨hs,(operator_exists_iff P ν).trans hs,fun hin =>
    ⟨particle_closable (hs.mpr hin),sharp_charge_closable h hin,
      (closed_energy_lower_iff (hs.mpr hin) _).mpr (hb hin)⟩,hc⟩

end
end Stability
