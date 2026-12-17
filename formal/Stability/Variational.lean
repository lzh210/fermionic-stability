import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
Variational estimates for the two critical operators. A complex Hilbert space
can be regarded as a real one, with scalar product equal to the real part.
There is no assumption that the two operators commute.
-/
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Q (A : E →ₗ[ℝ] E) (x : E) : ℝ := ⟪x, A x⟫
def gap (A : E →ₗ[ℝ] E) (x : E) : ℝ := ⟪x, x⟫ - Q A x

/-- Algebraic core of the separation estimate, with g = f - P f and h = P f. -/
theorem split_estimate (A P : E →ₗ[ℝ] E) (q : ℝ) (hp : 0 < q) (hq : q ≤ 1)
    (f : E) (ha : 0 ≤ Q A (P f))
    (bound : ∀ y : E, Q A (P f + y) - ⟪y, y⟫ ≤
      q^2 * (Q P f - ⟪P f, P f⟫)) :
    (1-q) * (gap A (f - P f) + (Q P f - ⟪P f, P f⟫)) ≤
      ⟪f, f⟫ - Q A f - Q P f := by
  have hb := bound (q • (f - P f))
  have hn : 0 ≤ (1-q) * Q A (P f) := mul_nonneg (sub_nonneg.mpr hq) ha
  apply le_of_mul_le_mul_left _ hp
  simp only [gap, Q, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at hb hn ⊢
  rw [real_inner_comm (P f) f] at hb ⊢
  linear_combination hb + hn

/-- Bounding the contribution of the lighter exchange by its single occurrence. -/
theorem light_estimate (L : E →ₗ[ℝ] E) (pos : ∀ x, 0 ≤ Q L x)
    (η W : ℝ) (hη : 0 < η) (hlt : η < 1) (h y : E) (hle : Q L y ≤ η * W) :
    Q L (h+y) - W ≤ Q L h / (1-η) := by
  have h₁ := pos (η • h - (1-η) • y)
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  apply le_of_mul_le_mul_left _ hη
  simp only [Q, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at *
  have hpos := sub_nonneg.mpr hlt.le
  linear_combination h₁ + (1-η) * hle

/-- The scalar completion of the square in each heavy-exchange angular mode. -/
theorem heavy_estimate {w G : ℝ} (hw : w < G) (h y : E) :
    w * ⟪h+y,h+y⟫ - G * ⟪y,y⟫ ≤ w*G/(G-w)*⟪h,h⟫ := by
  have hp := real_inner_self_nonneg (x := w • h - (G-w) • y)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hw)]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at *
  linear_combination hp

/-- The contraction margin using upward-rounded, independent estimates.
The analytic remainders are included once for each species. -/
theorem contraction_arithmetic {l r p : ℝ}
    (hl : l ≤ 55/1000) (hr : r ≤ 70/1000) (hp : p ≤ 735/1000) :
    p+r+1/250+(l+1/250)/(1-(13/250)/(1/8)) < (24/25:ℝ)^2 := by
  norm_num
  linarith

/-- Scalar concavity gap of the negative resolvent, with positive denominators. -/
theorem neg_resolvent_concave {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * (-1/x) + (1-t) * (-1/y) ≤ -1 / (t*x + (1-t)*y) := by
  have hd : 0 < t*x + (1-t)*y := by
    rcases ht.eq_or_lt with h | h
    · subst t; simpa using hy
    exact add_pos_of_pos_of_nonneg (mul_pos h hx)
      (mul_nonneg (sub_nonneg.mpr ht') hy.le)
  have H := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (x-y))
  field_simp
  linarith

end
end Stability
