import Stability.QuadraticIntegral

/-! Action of the pair kernel. For positive center energy every
evaluation is defined by an absolutely convergent integral. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def action {X : Type*} [MeasureSpace X] (K : X × X → ℝ) (u : X → ℂ) (x : X) :=
  ∫ y, K (x,y) • u y

def pairOut (ω : ℝ) (u : Momentum → ℂ) (x : Momentum) :=
  (pairDiagonal ω x)⁻¹ • action (pairKernel ω) u x

def pairVariance (ω : ℝ) (u : Momentum → ℂ) :=
  formValue volume (pairKernel ω) u - (∫ x, pairDensity ω (pairOut ω u) x)

lemma complex_inner_re (z w : ℂ) : ⟪z,w⟫ = (w*conj z).re := by
  rw [real_inner_eq_re_inner ℂ]
  rfl

lemma integral_inner_right {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : Integrable f μ) (z : ℂ) :
    (∫ x, ⟪z,f x⟫ ∂μ) = ⟪z,∫ x, f x ∂μ⟫ := by
  simp only [complex_inner_re]
  rw [show (∫ x, (f x * conj z).re ∂μ) = (∫ x, f x * conj z ∂μ).re from
    integral_re (hf.mul_const (conj z)),integral_mul_const]

lemma action_inner {X : Type*} [MeasureSpace X] (K : X × X → ℝ) (u v : X → ℂ) (x : X)
    (hi : Integrable (fun y => K (x,y) • v y)) :
    (∫ y, mixedPair K u v (x,y)) = ⟪u x,action K v x⟫ := by
  rw [action,← integral_inner_right hi (u x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [real_inner_smul_right,real_inner_comm,complex_inner_re]
  rfl

variable {ω : ℝ} {u v : Momentum → ℂ}

lemma pair_diagonal_pos (hω : 0 < ω) (x : Momentum) : 0 < pairDiagonal ω x := by
  unfold pairDiagonal; positivity

lemma pair_row_lower (hω : 0 < ω) (x : Momentum) :
    pairDiagonal ω x ≤ 4*pairRow ω x := by
  have hd := pair_diagonal_pos hω x
  have hh : 4*ω ≤ 3*pairDiagonal ω x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,pair_diagonal_sq]
    nlinarith [sq_nonneg ‖x‖]
  rw [pairRow]
  linarith

lemma pair_row_pos (hω : 0 < ω) (x : Momentum) : 0 < pairRow ω x := by
  linarith [pair_row_lower hω x,pair_diagonal_pos hω x]

lemma pair_slicenorm (hω : 0 < ω) (hu : PairSlice ω u) : Integrable (fun x => ‖u x‖^2) := by
  have hi := (omega_integrable hω.le hu.meas hu.finite).const_mul ω⁻¹
  simpa only [omegaDensity,inv_mul_cancel_left₀ hω.ne'] using hi

lemma pair_column_integral (hω : 0 < ω) (x y : Momentum) :
    Integrable (fun t => pairKernel ω (x,t)*pairKernel ω (y,t)) ∧
    (∫ t, pairKernel ω (x,t)*pairKernel ω (y,t)) =
      1/(2*π^2*(pairDiagonal ω x + pairDiagonal ω y)) := by
  have h (z t : Momentum) : ‖z‖^2+‖t‖^2+2*ω^2 = ‖t‖^2+pairDiagonal ω z^2 := by
    rw [pair_diagonal_sq]; ring
  have he : (fun t => pairKernel ω (x,t)*pairKernel ω (y,t)) =
      fun t => (1/(2*π^2))^2*resolventProduct (pairDiagonal ω x) (pairDiagonal ω y) t := by
    funext t
    simp only [pairKernel,resolventProduct,h,one_div,mul_inv_rev]
    ring
  obtain ⟨hi,hv⟩ := resolvent_integral (pair_diagonal_pos hω x).le (pair_diagonal_pos hω y)
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hv]
  have := pair_diagonal_pos hω x
  have := pair_diagonal_pos hω y
  field_simp

lemma pair_action_integrable (hω : 0 < ω) (hu : PairSlice ω u) (x : Momentum) :
    Integrable (fun y => pairKernel ω (x,y) • u y) := by
  have hi := (pair_column_integral hω x x).1
  simp_rw [← sq] at hi
  exact (integral_product (g:=fun y => pairKernel ω (x,y))
    (by unfold pairKernel; fun_prop) hu.meas.aestronglyMeasurable hi (pair_slicenorm hω hu)).1

lemma pair_action_out (hω : 0 < ω) (u : Momentum → ℂ) (x : Momentum) :
    action (pairKernel ω) u x = pairDiagonal ω x • pairOut ω u x := by
  rw [pairOut,smul_inv_smul₀ (pair_diagonal_pos hω x).ne']

theorem pair_action_integral (hω : 0 < ω) (hu : PairSlice ω u) (hv : PairSlice ω v) :
    Integrable (fun x => pairDiagonal ω x * ⟪u x,pairOut ω v x⟫) ∧
    (∫ p, mixedPair (pairKernel ω) u v p) = ∫ x, pairDiagonal ω x * ⟪u x,pairOut ω v x⟫ := by
  obtain ⟨hi,hv'⟩ := norm_fiber (pair_mixed_bound hω.le hu.meas hv.meas hu.finite hv.finite).1
  have he (x : Momentum) : (∫ y, mixedPair (pairKernel ω) u v (x,y)) =
      pairDiagonal ω x * ⟪u x,pairOut ω v x⟫ := by
    rw [action_inner _ _ _ x (pair_action_integrable hω hv x),pair_action_out hω,real_inner_smul_right]
  simp_rw [he] at hi hv'
  exact ⟨hi,hv'.symm⟩

end
end Stability
