import Stability.SignedRow
import Stability.SingleParity

/-! The homogeneous weighted single-exchange Schur integral is a
reciprocal average. All powers of the dilation are kept explicit. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {a s : ℝ} {n x : Momentum}

lemma weighted_trimer_integrable (ha : 0 < a) (hb : a < 1)
    (hn : ‖n‖ = 1) (hs : 0 < s) :
    Integrable (fun z => trimerRowDensity a n z * weight (s/‖z‖)) := by
  apply (trimer_row_integrable ha hb hn).norm.mono'
  · apply Measurable.aestronglyMeasurable
    unfold trimerRowDensity rowDenom weight
    fun_prop
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs (weight _),abs_of_pos (weight_pos (by positivity))]
  exact mul_le_of_le_one_right (norm_nonneg _) ((weight_antitone le_rfl
    (by positivity : 0 ≤ s/‖z‖)).trans (by norm_num [weight]))

lemma weighted_trimer_average (ha : 0 < a) (hb : a < 1)
    (hn : ‖n‖ = 1) (hs : 0 < s) :
    (∫ z, trimerRowDensity a n z * weight (s/‖z‖)) =
      2*π^2*√(1-a^2)*lawAverage (heavyProb a n) s := by
  let f := fun z => trimerRowDensity a n z * weight (s/‖z‖)
  have hi : Integrable f := weighted_trimer_integrable ha hb hn hs
  have hp : 0 < 1-a^2 := by nlinarith
  have he : (fun z => heavyProb a n z*weight (s/‖z‖)) =
      fun z => (f z + f (-z))/2 / (2*π^2*√(1-a^2)) := by
    funext z
    simp only [f,heavyProb,pairedRow,norm_neg]
    ring
  rw [lawAverage,he,integral_div,integral_div,integral_add hi hi.comp_neg,integral_neg_eq_self]
  unfold f
  field_simp
  ring

lemma heavy_weight_scale (a : ℝ) (hx : x ≠ 0)
    (s : ℝ) (z : Momentum) :
    directed a 0 (spectralWeight (s/√(1-a^2))) (direction x) x (‖x‖ • (-z)) =
      1/(2*π^2*‖x‖^4) * (trimerRowDensity a (direction x) z *
      weight (s/(√(1-a^2)*‖x‖)/‖z‖)) := by
  have hp := norm_pos_iff.mpr hx
  have hh := directed_scale (m:=0) hx hp (by ring) a z
  rw [mul_div_cancel_right₀ _ hp.ne'] at hh
  have he : spectralWeight (s/√(1-a^2)) ‖‖x‖ • (-z)‖ = weight (s/(√(1-a^2)*‖x‖)/‖z‖) := by
    rw [spectralWeight,abs_of_nonneg (norm_nonneg _),norm_smul,Real.norm_of_nonneg hp.le,
      norm_neg,div_div,div_div,mul_assoc]
  rw [← mul_assoc,← hh,directed,directed,he]
  ring

lemma heavy_law_row (ha : 0 < a) (hb : a < 1) (hx : x ≠ 0) (hs : 0 < s) :
    dirRow a 0 (spectralWeight (s/√(1-a^2))) x =
      lawRow (heavyProb a (direction x)) s (√(1-a^2)*‖x‖) := by
  have hp := norm_pos_iff.mpr hx
  have hh : 0 < 1-a^2 := by nlinarith
  have ht : 0 < s/(√(1-a^2)*‖x‖) := by positivity
  let f := directed a 0 (spectralWeight (s/√(1-a^2))) (direction x) x
  have hv : (∫ z, f (‖x‖ • (-z))) = (‖x‖^3)⁻¹ * ∫ y, f y := by
    rw [integral_neg_eq_self (fun z => f (‖x‖ • z)) volume,Measure.integral_comp_smul,
      finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (by positivity),smul_eq_mul]
  have he : spectralWeight (s/√(1-a^2)) ‖x‖ = weight (s/(√(1-a^2)*‖x‖)) := by
    rw [spectralWeight,abs_of_nonneg (norm_nonneg _),div_div]
  unfold f at hv
  simp_rw [heavy_weight_scale a hx s] at hv
  rw [integral_const_mul,weighted_trimer_average ha hb (norm_direction hx) ht] at hv
  rw [dirRow,he,lawRow]
  have hq := weight_pos ht.le
  field_simp at hv ⊢
  rw [hv]

end
end Stability
