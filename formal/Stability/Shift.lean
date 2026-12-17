import Stability.Weight
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Combining the signed estimates from the shifted Schur weight. In particular
the first coefficient in a harmonic mean can be negative. A lower bound on
the sum of coefficients is essential.
-/

open scoped RealInnerProductSpace
namespace Stability
noncomputable section

theorem channel_geometry {V U X Y u v : ℝ} (hV : 0 ≤ V) (hV' : V ≤ 1/5)
    (rot : U^2+V^2=1) (hxy : X^2+Y^2=1) (huv : u^2+v^2=1)
    (angle : (U*X-V*Y)^2 ≤ u^2) :
    2/5 ≤ (1-X)+(1-v) := by
  have h₁ : (1+V)*(Y^2+(U*X-V*Y)^2-(1-V)*(X^2+Y^2)) =
      V*(U*X-(1+V)*Y)^2 := by
    linear_combination X^2*rot
  have h₂ := nonneg_of_mul_nonneg_right
    (h₁.symm ▸ mul_nonneg hV (sq_nonneg (U*X-(1+V)*Y))) (by linarith : 0 < 1+V)
  rw [hxy] at h₂
  nlinarith [sq_nonneg (1-X),sq_nonneg (1-v)]

def combined (q : ℝ) := q*(q+3/10)/(2*q+3/10)

theorem quotient_min {q m n : ℝ} (hq : -(7/50) ≤ q)
    (hm : q ≤ m) (hn : q ≤ n) (hs : 2*q+3/10 ≤ m+n) :
    combined q ≤ m*n/(m+n) := by
  have hp : 0 < 2*q+3/10 := by linarith
  have hp' : 0 < m+n := by linarith
  unfold combined
  rw [div_le_div_iff₀ hp hp']
  have h₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hn)) hp.le
  have h₂ := mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hs)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem harmonic_lower {m n : ℝ} (hp : 0 < m+n) (g h : E) :
    m*n/(m+n)*⟪g+h,g+h⟫ ≤ m*⟪g,g⟫+n*⟪h,h⟫ := by
  have hh := real_inner_self_nonneg (x := m • g - n • h)
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at *
  linear_combination hh

theorem signed_recombination {x m n : ℝ} (hx : 0 < x)
    (hm : signedBound x ≤ m) (hn : signedBound x ≤ n)
    (hs : 2*signedBound x+3/10 ≤ m+n) (g h : E) :
    combined (signedBound x)*⟪g+h,g+h⟫ ≤ m*⟪g,g⟫+n*⟪h,h⟫ := by
  have hq := (signed_range hx).1
  have hp : 0 < m+n := by linarith
  exact (mul_le_mul_of_nonneg_right (quotient_min hq hm hn hs)
    (real_inner_self_nonneg (x := g+h))).trans (harmonic_lower hp _ _)

theorem small_quotient {x : ℝ} (hx : 0 < x) (hs : x ≤ 1) :
    9/10 * signedBound x ≤ combined (signedBound x) := by
  have hq := (signed_range hx).2
  have hp : 0 ≤ signedBound x := by
    rw [signedBound,if_pos hs]
    have : 0 ≤ 1-x := by linarith
    positivity
  unfold combined
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem large_quotient {x : ℝ} (h : 1 < x) :
    -(x/20) ≤ combined (signedBound x) := by
  have hx : 0 < x := by linarith
  have h₁ := (signed_range hx).1
  have hp : 0 < 2*signedBound x+3/10 := by linarith
  unfold combined
  rw [le_div_iff₀ hp, signedBound, if_neg (not_le_of_gt h)]
  field_simp
  nlinarith [sq_nonneg x, pow_pos hx 3]

theorem small_polynomial {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    x/10/50 ≤ (x/21)*(x/10)+8/225*(9/10*signedBound x) := by
  rw [signedBound, if_pos h]
  field_simp
  nlinarith [sq_nonneg (1660*x-277), pow_pos hx 3, pow_pos hx 4]

theorem sqrt_small {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    (x/21)*(x/10) ≤ Real.sqrt (1+(x/10)^2)-1 := by
  rw [le_sub_iff_add_le, Real.le_sqrt (by positivity) (by positivity)]
  have h₁ : x^2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h₁)]

theorem sqrt_large {x : ℝ} (h : 1 < x) :
    (1/21)*(x/10) ≤ Real.sqrt (1+(x/10)^2)-1 := by
  have : 0 < x := by linarith
  rw [le_sub_iff_add_le, Real.le_sqrt (by positivity) (by positivity)]
  nlinarith

/-- The normalized fiber lower bound at x = 10 sqrt(λ) / D. -/
theorem shift_factor {x : ℝ} (hx : 0 < x) :
    x/10/50 ≤ Real.sqrt (1+(x/10)^2)-1 + 8/225*combined (signedBound x) := by
  rcases le_or_gt x 1 with h|h
  · linarith [small_polynomial hx h, sqrt_small hx h, small_quotient hx h]
  · linarith [sqrt_large h, large_quotient h]

theorem pointwise_shift {x X v : ℝ} (hx : 0 < x) (hX : X ≤ 1) (hv : v ≤ 1)
    (hsep : 2/5 ≤ (1-X)+(1-v)) (g h : E) :
    x/10/50 * ⟪g+h,g+h⟫ ≤
    (Real.sqrt (1+(x/10)^2)-1)*⟪g+h,g+h⟫ +
    8/225*((signedBound x+3/4*(1-X))*⟪g,g⟫+(signedBound x+3/4*(1-v))*⟪h,h⟫) := by
  have h₁ := signed_recombination (m := signedBound x+3/4*(1-X))
    (n := signedBound x+3/4*(1-v)) hx (by linarith) (by linarith) (by linarith) g h
  have h₂ := mul_le_mul_of_nonneg_right (shift_factor hx) (real_inner_self_nonneg (x := g+h))
  linarith

/-- Nonnegative regular energy plus the shift lower bound controls the
full energy. Here n is the squared particle norm and r the squared charge norm. -/
theorem lower_bound {ν σ n r T F : ℝ} (hr : 0 ≤ r)
    (hσ : 0 ≤ σ / 50 + ν)
    (ht : σ*r ≤ 50*T)
    (hf : 8*Real.pi^2*(T+ν*r) ≤ F+σ^2*n) :
    -σ^2*n ≤ F := by
  have h : 0 ≤ T + ν*r := by linarith [mul_nonneg hσ hr]
  have h₁ : 0 ≤ 8*Real.pi^2*(T+ν*r) := mul_nonneg (by positivity) h
  linarith
end
end Stability
