import Stability.TrioHamiltonian
import Stability.HamiltonianSharp
import Stability.TrioComparison

/-! The sharp stability interval, the closed form, and the associated
Hamiltonian. Uniqueness is with respect to the specified variational graph. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

structure TrioRepresentsClosure (P : LabPoint) (ν : ℝ) (A : TrioOperator) : Prop where
  graph : TrioFriedrichsGraph P ν A
  selfadjoint : IsSelfAdjoint A
  closed : A.IsClosed
  dense : Dense (A.domain : Set TrioSpace)
  value : ∀ x : A.domain,
    TrioClosedEnergy P ν (x:TrioSpace) (⟪A x,(x:TrioSpace)⟫).re
  bounds : ∀ b, OperatorLower A b ↔ TrioBound P ν b
  lower : OperatorLower A (-64*(max 0 (-ν))^2)

theorem trio_represents_closure {P : LabPoint} {ν : ℝ} (h : TrioStable P ν) :
    TrioRepresentsClosure P ν (trioHamiltonian h) :=
  ⟨trio_hamiltonian_graph h,trio_hamiltonian_selfadjoint h,trio_hamiltonian_closed h,trio_hamiltonian_dense h,
    trio_hamiltonian_energy h,trio_hamiltonian_lower_iff h,trio_hamiltonian_lower h⟩

theorem trio_operator_exists_iff (P : LabPoint) (ν : ℝ) :
    (∃! A, TrioRepresentsClosure P ν A) ↔ TrioStable P ν := by
  constructor
  · rintro ⟨_,h,_⟩
    exact trio_friedrichs_implies_stable h.graph
  intro h
  exact ⟨_,trio_represents_closure h,
    fun _ k => trio_friedrichs_graph_unique k.graph (trio_hamiltonian_graph h)⟩

theorem four_operator_iff_both_three (P Q R : LabPoint) (hQ : Q.a = P.a)
    (hR : R.a = 1-P.a) (ν η ζ : ℝ) :
    (∃! A, RepresentsClosure P ν A) ↔
      (∃! B, TrioRepresentsClosure Q η B) ∧ (∃! C, TrioRepresentsClosure R ζ C) := by
  rw [operator_exists_iff,trio_operator_exists_iff,trio_operator_exists_iff]
  exact four_iff_both_three P Q R hQ hR ν η ζ

theorem four_operator_iff_heavy_three (P Q : LabPoint) (hp : 1/2 ≤ P.a)
    (hQ : Q.a = P.a) (ν η : ℝ) :
    (∃! A, RepresentsClosure P ν A) ↔ (∃! B, TrioRepresentsClosure Q η B) := by
  rw [operator_exists_iff,trio_operator_exists_iff]
  exact four_iff_heavy_three P Q hp hQ ν η

theorem verified_joint_threshold :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β = α) ∧
    13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (P Q : LabPoint), 1/2 ≤ P.a → Q.a = P.a → ∀ (ν η : ℝ),
      (Stable P ν ↔ TrioStable Q η) ∧
      ((∃! A, RepresentsClosure P ν A) ↔ P.a/(1-P.a) ≤ α) ∧
      ((∃! B, TrioRepresentsClosure Q η B) ↔ P.a/(1-P.a) ≤ α) ∧
      (P.a/(1-P.a) ≤ α →
        ParticleClosable P ν ∧ TrioClosable Q η ∧
        (∀ x e, ClosedEnergy P ν x e → -2500*(max 0 (-ν))^2*‖x‖^2 ≤ e) ∧
        (∀ x e, TrioClosedEnergy Q η x e → -64*(max 0 (-η))^2*‖x‖^2 ≤ e)) ∧
      (α < P.a/(1-P.a) → Unbounded P ν ∧ TrioUnbounded Q η) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  refine ⟨α,h,hu,hl,hr,?_⟩
  intro P Q hp hQ ν η
  have hi := four_iff_heavy_three P Q hp hQ ν η
  obtain ⟨he,hb,hc⟩ := trio_threshold h Q η
  rw [hQ] at he hb hc
  refine ⟨hi,(operator_exists_iff P ν).trans (hi.trans he),
    (trio_operator_exists_iff Q η).trans he,?_,?_⟩
  · intro hm
    have h₃ := he.mpr hm
    have h₄ := hi.mpr h₃
    obtain ⟨h₀,h₁,_⟩ := sharp_threshold h P ν
    exact ⟨particle_closable h₄,trio_closable h₃,
      (closed_energy_lower_iff h₄ _).mpr (h₁ (h₀.mp h₄)),
      (trio_closed_energy_lower_iff h₃ _).mpr (hb hm)⟩
  intro hm
  exact ⟨(sharp_threshold h P ν).2.2 (fun h₀ => hm.not_ge h₀.2),hc hm⟩

end
end Stability

