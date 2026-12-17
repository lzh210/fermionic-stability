import Stability.SignedRow

/-! A weighted Schur bound for the full pair kernel, using the
inversion-invariant law only at zero center momentum. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def doubleWeight (s : ℝ) (z : Momentum) := spectralWeight s ‖z‖ / ‖z‖^2
def doubleShiftPrice (ω s : ℝ) (x : Momentum) := signedPrice s ‖x‖ (pairDiagonal ω x)

lemma double_weight_nonneg {s : ℝ} (hs : 0 < s) (z : Momentum) : 0 ≤ doubleWeight s z :=
  div_nonneg ((spectral_row_weight hs.le).pos _).le (sq_nonneg _)

lemma double_weight_positive {s : ℝ} (hs : 0 < s) : ∀ᵐ z, 0 < doubleWeight s z := by
  filter_upwards [momentum_ne_zero] with z hz
  exact div_pos ((spectral_row_weight hs.le).pos _) (by positivity)

lemma pair_diag_norm (ω : ℝ) (x : Momentum) : ‖x‖ ≤ pairDiagonal ω x := by
  rw [pairDiagonal,Real.le_sqrt (norm_nonneg _) (by positivity)]
  linarith [sq_nonneg ω]

lemma double_weight_scale (s : ℝ) {x : Momentum} (hx : x ≠ 0) (z : Momentum) :
    |pairKernel 0 (x,‖x‖ • z)| * doubleWeight s (‖x‖ • z) =
      (‖x‖^4)⁻¹ * (doubleProb z * weight (s/‖x‖/‖z‖)) := by
  have hp := norm_pos_iff.mpr hx
  rw [abs_of_nonneg (pair_kernel_nonneg _ _)]
  simp only [pairKernel,doubleWeight,spectralWeight,abs_mul,abs_of_nonneg (norm_nonneg _),
    doubleProb,resolventProduct,norm_smul,Real.norm_of_nonneg hp.le,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,one_pow,div_div]
  rw [show ‖x‖^2+(‖x‖*‖z‖)^2 = ‖x‖^2*(‖z‖^2+1) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

lemma double_zero_row {s : ℝ} (hs : 0 < s) {x : Momentum} (hx : x ≠ 0) :
    Integrable (fun y => |pairKernel 0 (x,y)| * doubleWeight s y) ∧
    (∫ y, |pairKernel 0 (x,y)| * doubleWeight s y) =
      lawRow doubleProb s ‖x‖ * doubleWeight s x := by
  let f := fun y => |pairKernel 0 (x,y)| * doubleWeight s y
  have hp := norm_pos_iff.mpr hx
  have ht := law_average_integrable double_reciprocal_law (by positivity : 0 ≤ s/‖x‖)
  constructor
  · rw [← integrable_comp_smul_iff volume f hp.ne']
    simp_rw [f,double_weight_scale s hx]
    exact ht.const_mul _
  have hv := Measure.integral_comp_smul volume f ‖x‖
  unfold f at hv
  simp_rw [double_weight_scale s hx] at hv
  rw [finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (by positivity),smul_eq_mul,
    integral_const_mul] at hv
  have hh := weight_pos (by positivity : 0 ≤ s/‖x‖)
  rw [lawRow,doubleWeight,spectralWeight,abs_of_nonneg (norm_nonneg _),lawAverage]
  field_simp at hv ⊢
  exact hv.symm

lemma double_signed_row (ω : ℝ) {s : ℝ} (hs : 0 < s) {x : Momentum} (hx : x ≠ 0) :
    Integrable (fun y => |pairKernel ω (x,y)| * doubleWeight s y) ∧
    (∫ y, |pairKernel ω (x,y)| * doubleWeight s y) ≤
      doubleShiftPrice ω s x * doubleWeight s x := by
  have hd (y : Momentum) : |pairKernel ω (x,y)| * doubleWeight s y ≤
      |pairKernel 0 (x,y)| * doubleWeight s y := by
    rw [abs_of_nonneg (pair_kernel_nonneg _ _),abs_of_nonneg (pair_kernel_nonneg _ _)]
    apply mul_le_mul_of_nonneg_right _ (double_weight_nonneg hs y)
    simp only [pairKernel]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨hi,hv⟩ := double_zero_row hs hx
  have hj : Integrable (fun y => |pairKernel ω (x,y)| * doubleWeight s y) := by
    apply hi.mono'
    · apply Measurable.aestronglyMeasurable
      unfold pairKernel doubleWeight spectralWeight weight
      fun_prop
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (double_weight_nonneg hs y))]
    exact hd y
  refine ⟨hj,(integral_mono hj hi hd).trans ?_⟩
  rw [hv]
  exact mul_le_mul_of_nonneg_right (signed_law_bound double_reciprocal_law hs
    (norm_pos_iff.mpr hx) (pair_diag_norm _ _)) (double_weight_nonneg hs _)

theorem double_signed_bound {ω s : ℝ} (hs : 0 < s) {u : Momentum → ℂ}
    (hu : Measurable u) (hi : Integrable (pairDensity ω u)) :
    Integrable (fun x => doubleShiftPrice ω s x*‖u x‖^2) ∧
    Integrable (kernelForm (pairKernel ω) u) (volume.prod volume) ∧
    formValue volume (pairKernel ω) u ≤ ∫ x, doubleShiftPrice ω s x*‖u x‖^2 := by
  have hj := signed_price_integrable hs (d:=pairDiagonal ω) measurable_norm
    (by unfold pairDiagonal; fun_prop)
    (momentum_ne_zero.mono fun x hx => ⟨norm_pos_iff.mpr hx,pair_diag_norm _ _⟩) hu hi
  have h := weighted_schur (r:=doubleShiftPrice ω s) (pair_exact_row (ω:=|ω|) (abs_nonneg _)).kernel
    (pair_exact_row (ω:=|ω|) (abs_nonneg _)).symm
    (by unfold doubleWeight spectralWeight weight; fun_prop) hu
    (double_weight_nonneg hs) (double_weight_positive hs)
  have hK : pairKernel |ω| = pairKernel ω := by funext p; simp [pairKernel]
  rw [hK] at h
  have hh := h (momentum_ne_zero.mono fun _ hx => double_signed_row ω hs hx) hj
  exact ⟨hj,hh.1,(Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans hh.2)⟩

end
end Stability
