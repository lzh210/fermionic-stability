import Stability.SingleAbsolute

/-! A hyperplane reflection turns the sign of the odd kernel into the
product of two coordinate signs. This gives a scalar Schur test in a
sector odd in one coordinate. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

def mirror (n : Momentum) : Momentum ≃ₗᵢ[ℝ] Momentum :=
  (Submodule.span ℝ ({n} : Set Momentum))ᗮ.reflection

variable {n : Momentum}

lemma mirror_involution (n x : Momentum) : mirror n (mirror n x) = x :=
  Submodule.reflection_reflection _ _

lemma mirror_formula (hn : ‖n‖ = 1) (x : Momentum) :
    mirror n x = x-(2*⟪n,x⟫) • n := by
  rw [mirror,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    hn,RCLike.ofReal_one,one_pow,div_one,neg_sub,two_smul ℕ,mul_smul,two_smul ℝ]

lemma mirror_coordinate (hn : ‖n‖ = 1) (x : Momentum) :
    ⟪n,mirror n x⟫ = -⟪n,x⟫ := by
  rw [mirror_formula hn,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

lemma projection_ne_zero (hn : ‖n‖ = 1) : ∀ᵐ x : Momentum, ⟪n,x⟫ ≠ 0 := by
  obtain ⟨R,hr⟩ := projection_rotation hn
  have hv := cartesian_volume.comp R.measurePreserving
  have hh : ∀ᵐ z : Space3, z.1 ≠ 0 := by
    rw [Measure.volume_eq_prod ℝ Plane]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ t : ℝ, t ≠ 0 by rw [ae_iff]; simp)
  simpa only [Function.comp_apply,hr] using hv.quasiMeasurePreserving.ae hh

def reflectedKernel (K : Pair3 → ℝ) (R : Momentum ≃ₗᵢ[ℝ] Momentum) (p : Pair3) :=
  (K p-K (p.1,R p.2))/2

lemma single_diag_symmetry (c m : ℝ) (R : Momentum ≃ₗᵢ[ℝ] Momentum)
    (x y : Momentum) :
    singleKernel c m (R x,R y) = singleKernel c m (x,y) := by
  simp only [singleKernel,singleSquare,R.norm_map,R.inner_map_map]

lemma single_reflected_symm (c m : ℝ) (R : Momentum ≃ₗᵢ[ℝ] Momentum)
    (hR : Function.Involutive R) (x y : Momentum) :
    reflectedKernel (singleKernel c m) R (x,y) = reflectedKernel (singleKernel c m) R (y,x) := by
  simp only [reflectedKernel]
  rw [single_kernel_symm _ _ x y,← single_diag_symmetry c m R x (R y),hR,
    single_kernel_symm _ _ (R x) y]

lemma square_mirror (hn : ‖n‖ = 1) (x y : Momentum) (c : ℝ) :
    singleSquare c (x,mirror n y) = singleSquare c (x,y) + 4*c*⟪n,x⟫*⟪n,y⟫ := by
  simp only [singleSquare,(mirror n).norm_map]
  rw [mirror_formula hn,inner_sub_right,real_inner_smul_right,real_inner_comm x n]
  ring

lemma mirror_sign (hn : ‖n‖ = 1) {c m : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hm : 0 ≤ m) {x : Momentum} (hx : x ≠ 0) (y : Momentum) :
    0 ≤ reflectedKernel (singleKernel c m) (mirror n) (x,y)*⟪n,x⟫*⟪n,y⟫ := by
  have h (z : Momentum) : 0 < singleSquare c (x,z)+m := by
    have hh : 0 < (1-c)*(‖x‖^2+‖z‖^2) := mul_pos (sub_pos.mpr hc') (by positivity)
    exact add_pos_of_pos_of_nonneg (hh.trans_le (single_square_lower hc.le (x,z))) hm
  have h₁ := h y
  have h₂ := h (mirror n y)
  simp only [reflectedKernel,singleKernel]
  field_simp
  rw [square_mirror hn]
  linarith [mul_nonneg hc.le (sq_nonneg (⟪n,x⟫*⟪n,y⟫))]

lemma absolute_sign_product {x y k : ℝ} (hx : x ≠ 0) (h : 0 ≤ k*x*y) :
    |k| *|y| = x/|x| *(k*y) := by
  rw [← abs_mul]
  have h₁ : |k*y| *|x| = k*x*y := by
    rw [← abs_mul,mul_right_comm,abs_of_nonneg h]
  field_simp
  linarith

end
end Stability
