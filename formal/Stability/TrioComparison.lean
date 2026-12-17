import Stability.TrioCollapse
import Stability.Sharp

/-! Direct comparison of particle forms. The positive shifts and the
three finite real couplings are all independent. -/
open Real Set
namespace Stability
noncomputable section

theorem verified_trio_threshold :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β = α) ∧
    13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (P : LabPoint) (ν : ℝ),
      (TrioStable P ν ↔ P.a/(1-P.a) ≤ α) ∧
      (P.a/(1-P.a) ≤ α → ∀ (ψ : Pair3 → ℂ) (u : Momentum → ℂ),
        TrioFermionic ψ → TrioAdmissible P ψ u →
        -64*(max 0 (-ν))^2 * massNorm ψ ≤ trioForm P ν ψ u) ∧
      (α < P.a/(1-P.a) → ∀ target : ℝ, ∃ (ψ : Pair3 → ℂ) (u : Momentum → ℂ),
        TrioFermionic ψ ∧ TrioAdmissible P ψ u ∧ massNorm ψ = 1 ∧ trioForm P ν ψ u < target) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  exact ⟨α,h,hu,hl,hr,trio_threshold h⟩

theorem full_trimer_test (P : LabPoint) (ν : ℝ) :
    TrioStable P ν ↔ TrimerTest P.a := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  exact (trio_threshold h P ν).1.trans (trimer_test_iff h P.pos P.small).symm

theorem four_iff_both_three (P Q R : LabPoint) (hQ : Q.a = P.a) (hR : R.a = 1-P.a)
    (ν η ζ : ℝ) : Stable P ν ↔ TrioStable Q η ∧ TrioStable R ζ := by
  rw [full_trimer_test,full_trimer_test,hQ,hR,stability_iff_trimers]

theorem four_iff_heavy_three (P Q : LabPoint) (hp : 1/2 ≤ P.a) (hQ : Q.a = P.a)
    (ν η : ℝ) : Stable P ν ↔ TrioStable Q η := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  have hh : 1 ≤ α := by linarith [(critical_ratio_bracket h).1]
  have hb := sub_pos.mpr P.small
  have hr : 1/α ≤ P.a/(1-P.a) := by
    apply le_trans (b:=1)
    · exact (div_le_one h.1).mpr hh
    exact (one_le_div hb).mpr (by linarith)
  rw [(sharp_threshold h P ν).1,(trio_threshold h Q η).1,hQ,mem_Icc,and_iff_right hr]

end
end Stability

