import Stability.Variational
import Stability.Critical
import Stability.Geometry

/-!
Assemble the estimates in the paper as an abstract implication on an arbitrary
real inner product space. The integral bounds used as hypotheses are established
separately in the paper and the Arb programs.
-/
open scoped RealInnerProductSpace
open Real
namespace Stability
noncomputable section

theorem second_arithmetic {m b a l r p : ℝ}
    (hm : 0.495 ≤ m) (hb : b ≤ 0.704) (ha : a ≤ 0.551) (hl : l ≤ 0.054)
    (hr : r ≤ 0.109) (hp : p ≤ 0.70) :
    max p (b+a+1/2-2*m)+r+1/250+(l+1/250)*(125/73) < (99/100:ℝ)^2 := by
  rcases le_total p (b+a+1/2-2*m) with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The allowance for the light channel in the contraction proof. -/
def lightFraction : ℝ := (13/250)/(1/8)

theorem abstract_endpoint (H L P : E →ₗ[ℝ] E) (f : E)
    (cost : E → ℝ)
    (hH : ∀ v, 0 ≤ Q H v) (hL : ∀ v, 0 ≤ Q L v)
    (light : ∀ y, Q L y ≤ lightFraction * cost y)
    (positive : 0 ≤ Q P f - ⟪P f, P f⟫)
    (heavyBudget : ∀ y,
      Q H (P f + y) - (⟪y,y⟫ - cost y) ≤
        (735/1000+70/1000+1/250) * (Q P f - ⟪P f, P f⟫))
    (lightBudget : Q L (P f) ≤ (55/1000+1/250) * (Q P f - ⟪P f, P f⟫)) :
    (1/25) * (gap (H+L) (f - P f) + (Q P f - ⟪P f, P f⟫)) ≤
      ⟪f,f⟫ - Q H f - Q L f - Q P f := by
  have addQ (v : E) : Q (H+L) v = Q H v + Q L v := by
    simp only [Q, LinearMap.add_apply, inner_add_right]
  have hc : ∀ y, Q (H+L) (P f + y) - ⟪y,y⟫ ≤
        (24/25:ℝ)^2 * (Q P f - ⟪P f, P f⟫) := by
    intro y
    have h₁ := light_estimate L hL lightFraction (cost y) (by norm_num [lightFraction])
      (by norm_num [lightFraction]) (P f) y (light y)
    have h₂ : Q L (P f) / (1-lightFraction) ≤
        (55/1000+1/250) / (1-lightFraction) * (Q P f - ⟪P f, P f⟫) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right lightBudget (by norm_num [lightFraction])
    have h₃ := mul_le_mul_of_nonneg_right
      (contraction_arithmetic (le_refl _) (le_refl _) (le_refl _)).le positive
    rw [addQ]
    unfold lightFraction at h₂ h₁
    linarith only [h₁, h₂, h₃, heavyBudget y]
  have h₄ := split_estimate (H+L) P (24/25) (by norm_num) (by norm_num) f
    (by rw [addQ]; exact add_nonneg (hH _) (hL _)) hc
  rw [addQ f] at h₄
  linarith

/-- Concavity propagates the lower bound between the reciprocal endpoints. -/
theorem interpolate {F : ℝ → ℝ} {a x bound : ℝ} (ha : 1/2 < a)
    (hx : 1-a ≤ x) (hy : x ≤ a) (hleft : bound ≤ F (1-a)) (hright : bound ≤ F a)
    (hc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t*F a + (1-t)*F (1-a) ≤ F (t*a + (1-t)*(1-a))) : bound ≤ F x := by
  let t := (x-(1-a))/(2*a-1)
  have hp : 0 < 2*a-1 := by linarith
  have h₁ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hp.le
  have h₂ : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : t*a + (1-t)*(1-a) = x := by
    have hmul : t * (2*a-1) = x-(1-a) := div_mul_cancel₀ _ hp.ne'
    linarith
  have h₃ := hc t h₁ h₂
  rw [he] at h₃
  linarith [mul_le_mul_of_nonneg_left hright h₁,
    mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr h₂)]

/-- A negative unitary witness yields an arbitrarily negative value after
dilation even with the linear correction from a finite inverse length. -/
theorem collapse {E₀ : ℝ} (h : E₀ < 0) (coupling target : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ^2*E₀ + σ*coupling < target := by
  let σ := 2 + |(coupling + |target|)/(-E₀)|
  have h₁ : 1 < σ := by unfold σ; linarith [abs_nonneg ((coupling+|target|)/(-E₀))]
  have h₂ : (coupling+|target|)/(-E₀) < σ := by
    unfold σ; linarith [le_abs_self ((coupling+|target|)/(-E₀))]
  have h₃ := (div_lt_iff₀ (neg_pos.mpr h)).mp h₂
  have hp : 0 < σ := by linarith
  refine ⟨σ, hp, ?_⟩
  have h₄ := mul_lt_mul_of_pos_left h₃ hp
  have h₅ := mul_le_mul_of_nonneg_right h₁.le (abs_nonneg target)
  nlinarith [neg_le_abs target]

end
end Stability

