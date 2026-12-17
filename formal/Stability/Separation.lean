import Stability.InternalShift
import Stability.Boundary

/-! Reduction of the exact stability interval to one homogeneous
six-dimensional statement at the heavy critical endpoint. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

def Separation (b : ℝ) : Prop :=
  ∀ f : Pair3 → ℂ, BaseCharge b f →
    ∃ g h : Pair3 → ℂ, BaseCharge b g ∧ BaseCharge b h ∧
      (∀ᵐ p, g p+h p=f p) ∧
      1/25*(singleDefect b g+pairDefect b h) ≤ singleDefect b f-adversePair b f

theorem internal_from_separation {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (sep : Separation (lightMass r)) : InternalLower (1-lightMass r) := by
  intro σ hs f hm hi
  rw [sub_sub_cancel] at hi
  have hf := internal_to_base hs.le hm hi
  obtain ⟨g,h,hg,hh,hv,hc⟩ := sep f hf
  have h₁ := shift_from_gaps hr he hs hf hi hg hh hv
  have hb := (critical_light hr he).1
  have ha := (light_parameters (critical_light hr he)).1
  have h₂ := single_internal_lower hb ha hs.le hf
  have h₃ := single_internal_lower (sub_pos.mpr ha) (sub_lt_self 1 hb) hs.le (base_flip hf)
  have h₄ := double_internal_upper hb ha hs.le hf hi
  rw [internalForm,sub_sub_cancel]
  unfold singleDefect adverseSingle at hc h₁
  linarith only [h₁,h₂,h₃,h₄,hc]

lemma mass_fraction {a α : ℝ} (ha : a < 1) (he : a/(1-a) = α) :
    1/(1+α) = 1-a := by
  have h := sub_pos.mpr ha
  have hs : 1+α = 1/(1-a) := by rw [← he]; field_simp; ring
  rw [hs,one_div,one_div,inv_inv]

theorem critical_from_separation {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (sep : Separation (lightMass r)) : CriticalEstimate r := by
  intro P hP
  apply charge_lower_from_internal
  have h := internal_from_separation hr he sep
  rw [lightMass,mass_fraction P.small hP,sub_sub_cancel] at h
  exact h

theorem separation_threshold {α : ℝ} (h : CriticalRatio α)
    (sep : Separation (1/(1+α))) (P : LabPoint) (ν : ℝ) :
    (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
    (P.a/(1-P.a) ∈ Icc (1/α) α → BoundAt P ν (-2500*(max 0 (-ν))^2)) := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := root_exists_unique
  rw [(critical_ratio_characterization hr he α).mp h] at sep ⊢
  have hc := (critical_unit_iff r).mpr (critical_from_separation hr he sep)
  exact ⟨threshold_from_unit hr he hc P ν,fun hm => stability_from_unit hr he hc hm.1 hm.2 ν⟩

end
end Stability
