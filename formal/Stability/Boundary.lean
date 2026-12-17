import Stability.Instability

/-! Public statements using the physical mass ratio. The supercritical
statement is unconditional. The lower bound in the other direction
takes one critical unit-shift estimate as an explicit hypothesis. -/
open Real Set
namespace Stability
noncomputable section

def trimerLambda (a : ℝ) := 2/(π*a^2)*(a/√(1-a^2)-arcsin a)
def CriticalRatio (α : ℝ) : Prop := 0 < α ∧ trimerLambda (α/(1+α)) = 1

lemma lambda_closed {a : ℝ} (h : 0 < a) (h' : a < 1) :
    trimerLambda a = row (tangent a) := by
  rw [← norm_eq_row h h',angularNorm,degree_one_integral h h',trimerLambda]
  have : 0 < 1-a^2 := by nlinarith
  field_simp

lemma critical_ratio_characterization {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (α : ℝ) : CriticalRatio α ↔ α = ratio r := by
  by_cases hα : 0 < α
  · let a := α/(1+α)
    have ha : 0 < a := by unfold a; positivity
    have hb : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hh : 0 < tangent a := by
      have : 0 < 1-a^2 := by nlinarith
      unfold tangent; positivity
    have hx : α = ratio (tangent a) := by
      rw [ratio_tangent ha hb,eq_div_iff (sub_pos.mpr hb).ne']
      unfold a
      field_simp
      ring
    change (0 < α ∧ trimerLambda a = 1) ↔ α = ratio r
    rw [and_iff_right hα,lambda_closed ha hb]
    constructor
    · intro h
      exact hx.trans (congrArg ratio (row_strict.injOn hh hr (h.trans he.symm)))
    intro h
    exact (congrArg row (ratio_strict.injOn hh hr (hx.symm.trans h))).trans he
  have hp : 0 < ratio r := by linarith [(root_bound hr he).1]
  exact iff_of_false (fun h => hα h.1) (fun h => hα (h.symm ▸ hp))

theorem critical_ratio_unique : ∃! α : ℝ, CriticalRatio α := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := root_exists_unique
  exact ⟨ratio r,(critical_ratio_characterization hr he _).mpr rfl,
    fun y hy => (critical_ratio_characterization hr he y).mp hy⟩

theorem critical_ratio_bracket {α : ℝ} (h : CriticalRatio α) :
    13.6069656978993 < α ∧ α < 13.6069656978995 := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := root_exists_unique
  rw [(critical_ratio_characterization hr he α).mp h]
  exact root_bound hr he

theorem outside_critical_interval {α : ℝ} (h : CriticalRatio α) (P : LabPoint)
    (hout : P.a/(1-P.a) ∉ Icc (1/α) α) (ν : ℝ) :
    Unbounded P ν ∧ ¬ Stable P ν := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := root_exists_unique
  rw [(critical_ratio_characterization hr he α).mp h] at hout
  have hu : Unbounded P ν := by
    rcases lt_or_ge (P.a/(1-P.a)) (1/ratio r) with hl|hl
    · exact reciprocal_unbounded hr he P hl ν
    exact supercritical_unbounded hr he P (lt_of_not_ge fun hu => hout ⟨hl,hu⟩) ν
  exact ⟨hu,unstable_of_unbounded hu⟩

theorem verified_instability :
    ∃ α : ℝ, CriticalRatio α ∧ 13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (P : LabPoint) (ν : ℝ), P.a/(1-P.a) ∉ Icc (1/α) α →
      ∀ target : ℝ, ∃ (ψ : Lab → ℂ) (u : Site → ℂ),
        Fermionic ψ ∧ Admissible P ψ u ∧ massNorm ψ = 1 ∧ fullForm P ν ψ u < target := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  obtain ⟨h₁,h₂⟩ := critical_ratio_bracket h
  exact ⟨α,h,h₁,h₂,fun P ν hout => (outside_critical_interval h P hout ν).1⟩

theorem conditional_threshold {α : ℝ} (h : CriticalRatio α)
    (endpoint : ∀ Q : LabPoint, Q.a/(1-Q.a) = α → Q.μ = 1 →
      ∀ u : Site → ℂ, Initial u → massNorm u/50 ≤ labT Q u)
    (P : LabPoint) (ν : ℝ) :
    (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
    (P.a/(1-P.a) ∈ Icc (1/α) α → BoundAt P ν (-2500*(max 0 (-ν))^2)) := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := root_exists_unique
  rw [(critical_ratio_characterization hr he α).mp h] at endpoint ⊢
  have hc : CriticalUnit r := by
    intro Q hQ hμ u hu
    rw [hμ,Real.sqrt_one,one_div,inv_mul_eq_div]
    exact endpoint Q hQ hμ u hu
  exact ⟨threshold_from_unit hr he hc P ν,fun hm => stability_from_unit hr he hc hm.1 hm.2 ν⟩

end
end Stability
