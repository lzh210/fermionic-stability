import Stability.RectangleProof

/-! The critical interval for stability of the first kind of the
three-dimensional 2+2 point-interaction form. All finite couplings and
all positive auxiliary shifts are included. -/
open Real Set
namespace Stability
noncomputable section

theorem sharp_threshold {α : ℝ} (h : CriticalRatio α) (P : LabPoint) (ν : ℝ) :
    (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
    (P.a/(1-P.a) ∈ Icc (1/α) α → BoundAt P ν (-2500*(max 0 (-ν))^2)) ∧
    (P.a/(1-P.a) ∉ Icc (1/α) α → Unbounded P ν) := by
  obtain ⟨he,hb⟩ := rectangle_threshold h (heavy_rectangle h) (light_rectangle h) P ν
  exact ⟨he,hb,fun hout => (outside_critical_interval h P hout ν).1⟩

theorem verified_threshold :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β = α) ∧
    13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (P : LabPoint) (ν : ℝ),
      (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
      (P.a/(1-P.a) ∈ Icc (1/α) α → ∀ (ψ : Lab → ℂ) (u : Site → ℂ),
        Fermionic ψ → Admissible P ψ u →
        -2500*(max 0 (-ν))^2 * massNorm ψ ≤ fullForm P ν ψ u) ∧
      (P.a/(1-P.a) ∉ Icc (1/α) α → ∀ target : ℝ, ∃ (ψ : Lab → ℂ) (u : Site → ℂ),
        Fermionic ψ ∧ Admissible P ψ u ∧ massNorm ψ = 1 ∧ fullForm P ν ψ u < target) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  exact ⟨α,h,hu,hl,hr,sharp_threshold h⟩

def TrimerTest (c : ℝ) : Prop :=
  ∀ (m : ℝ), 0 ≤ m → ∀ u : Momentum → ℂ, SingleDomain u →
    0 ≤ bareCost c u + physicalValue c m u

theorem trimer_test_iff {α c : ℝ} (h : CriticalRatio α) (hc : 0 < c) (hc' : c < 1) :
    TrimerTest c ↔ c/(1-c) ≤ α := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := root_exists_unique
  rw [(critical_ratio_characterization hr he α).mp h]
  exact exact_single_threshold hr he hc hc'

theorem stability_iff_trimers (P : LabPoint) (ν : ℝ) :
    Stable P ν ↔ TrimerTest P.a ∧ TrimerTest (1-P.a) := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  have ha := P.pos
  have hb := sub_pos.mpr P.small
  have hα := h.1
  rw [(sharp_threshold h P ν).1,trimer_test_iff h ha P.small,
    trimer_test_iff h hb (sub_lt_self 1 ha),sub_sub_cancel,mem_Icc,and_comm]
  rw [div_le_div_iff₀ hα hb,div_le_iff₀ ha,one_mul,mul_comm P.a]

end
end Stability
