import Stability.Sharp

/-! The exact criterion for the shifted charge inequality. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section

theorem sharp_charge {α : ℝ} (h : CriticalRatio α) {P : LabPoint}
    (hin : P.a/(1-P.a) ∈ Icc (1/α) α) : ChargeLower P := by
  have hp := P.shift
  have hs := (sharp_threshold h P (-√P.μ/50)).2.1 hin
  rw [neg_div,neg_neg,max_eq_right (by positivity),
    show -2500*(√P.μ/50)^2 = -P.μ by
      rw [div_pow,Real.sq_sqrt hp.le]; ring] at hs
  intro u hu
  have hc := (bound_at_shift_iff (P:=P) (R:=P) rfl _).mp hs u hu
  linarith

theorem sharp_charge_iff {α : ℝ} (h : CriticalRatio α) (P : LabPoint) :
    (∀ u : Site → ℂ, Initial u → 0 ≤ labT P u) ↔ P.a/(1-P.a) ∈ Icc (1/α) α :=
  (unitary_stable_iff P).symm.trans (sharp_threshold h P 0).1

theorem sharp_lower_iff {α : ℝ} (h : CriticalRatio α) (P : LabPoint) :
    ChargeLower P ↔ P.a/(1-P.a) ∈ Icc (1/α) α := by
  refine ⟨fun hl => (sharp_charge_iff h P).mp fun u hu => ?_,sharp_charge h⟩
  exact (mul_nonneg (by positivity) (mass_norm_nonneg u)).trans (hl u hu)

lemma stable_charge_lower {P : LabPoint} {ν : ℝ} (h : Stable P ν) : ChargeLower P := by
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  exact sharp_charge hα ((sharp_threshold hα P ν).1.mp h)

lemma charge_lower_nonneg {P : LabPoint} (h : ChargeLower P) {u : Site → ℂ}
    (hu : Initial u) : 0 ≤ labT P u :=
  (mul_nonneg (by positivity) (mass_norm_nonneg u)).trans (h u hu)

end
end Stability
