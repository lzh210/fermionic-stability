import Stability.ReciprocalLaw
import Stability.IsotropicMoment
import Stability.SingleBound

/-! Bounds on the heavy radial moment. After averaging antipodal
vectors, compare to two projected radial densities. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 820000

def heavyProb (a : ℝ) (n z : Momentum) :=
  pairedRow a n z / (2*π^2*√(1-a^2))

variable {a : ℝ} {n z : Momentum}

lemma trimer_kelvin (a : ℝ) (n : Momentum) (hz : z ≠ 0) :
    trimerRowDensity a n (kelvin z) = ‖z‖^6*trimerRowDensity a n z := by
  have hp := norm_pos_iff.mpr hz
  have hd : rowDenom a n (kelvin z) = rowDenom a n z/‖z‖^2 := by
    rw [rowDenom,rowDenom,kelvin_norm,kelvin_apply,real_inner_smul_right]
    field_simp
    ring
  rw [trimerRowDensity,trimerRowDensity,hd,kelvin_norm,kelvin_apply,real_inner_smul_right]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  field_simp

lemma heavy_kelvin (a : ℝ) (n : Momentum) (hz : z ≠ 0) :
    heavyProb a n (kelvin z) = ‖z‖^6 * heavyProb a n z := by
  have he : -kelvin z = kelvin (-z) := by rw [kelvin_apply,kelvin_apply,norm_neg,smul_neg]
  rw [heavyProb,heavyProb,pairedRow,pairedRow,he,trimer_kelvin a n hz,
    trimer_kelvin a n (neg_ne_zero.mpr hz),norm_neg]
  ring

lemma heavy_prob_integral (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) :
    Integrable (heavyProb a n) ∧ (∫ z, heavyProb a n z) = angularNorm a := by
  have hi := trimer_row_integrable ha hb hn
  have hp : 0 < 1-a^2 := by nlinarith
  refine ⟨(paired_row_integrable ha hb hn).div_const _,?_⟩
  unfold heavyProb pairedRow
  rw [integral_div,integral_div,integral_add hi hi.comp_neg,integral_neg_eq_self,
    vector_row_identity ha hb hn]
  field_simp
  ring

lemma heavy_prob_nonneg (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) (z : Momentum) :
    0 ≤ heavyProb a n z :=
  div_nonneg (paired_row_positive ha hb hn z) (by positivity)

def heavyProduct (a : ℝ) (n z : Momentum) := rowDenom a n z * rowDenom a n (-z)

lemma heavy_product_expansion (a : ℝ) (n z : Momentum) :
    heavyProduct a n z = (1+‖z‖^2)^2-4*a^2*⟪n,z⟫^2 := by
  rw [heavyProduct,rowDenom,rowDenom,norm_neg,inner_neg_right]
  ring

lemma heavy_density_fraction (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) (hz : z ≠ 0) :
    heavyProb a n z = tangent a/π^2 * (⟪n,z⟫^2/(‖z‖^3*heavyProduct a n z)) := by
  have hp := row_denom_pos ha hb hn z
  have hq := row_denom_pos ha hb hn (-z)
  have hr : 0 < 1-a^2 := by nlinarith
  unfold heavyProb pairedRow trimerRowDensity heavyProduct tangent
  rw [norm_neg,inner_neg_right]
  field_simp
  unfold rowDenom
  rw [norm_neg,inner_neg_right]
  ring

lemma heavy_density_comparison (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) (hz : z ≠ 0) :
    tangent a/π^2 * projectedMoment lowerRad n z ≤ heavyProb a n z * qRad ‖z‖ ∧
    heavyProb a n z * qRad ‖z‖ ≤ tangent a/π^2 * projectedMoment upperRad n z := by
  have hp : 0 < 1-a^2 := by nlinarith
  have hs : 0 < tangent a/π^2 := by unfold tangent; positivity
  have hd : 0 < heavyProduct a n z :=
    mul_pos (row_denom_pos ha hb hn _) (row_denom_pos ha hb hn _)
  have hl : heavyProduct a n z ≤ (1+‖z‖^2)^2 := by
    rw [heavy_product_expansion]
    exact sub_le_self _ (by positivity)
  have hu : qRad ‖z‖*(1+‖z‖)^4 ≤ heavyProduct a n z := by
    have hh := abs_real_inner_le_norm n z
    rw [hn,one_mul] at hh
    have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at ht
    have he : qRad ‖z‖*(1+‖z‖)^4 = (‖z‖^2-1)^2 := by
      rw [qRad,add_comm 1 ‖z‖]
      field_simp
      ring
    rw [he,heavy_product_expansion]
    nlinarith [mul_nonneg hp.le (sq_nonneg ⟪n,z⟫)]
  have hr := norm_pos_iff.mpr hz
  rw [heavy_density_fraction ha hb hn hz,mul_assoc]
  constructor <;> apply mul_le_mul_of_nonneg_left _ hs.le
  · rw [projectedMoment,lowerRad]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ qRad ‖z‖*⟪n,z⟫^2 by unfold qRad; positivity)]
  rw [projectedMoment,upperRad]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg ⟪n,z⟫)]

theorem heavy_moment_interval (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) :
    radiusMoment (heavyProb a n) ∈ Icc
      (2*tangent a*(π-3)/(3*π)) (2*tangent a/(9*π)) := by
  have hi := probability_factor (heavy_prob_integral ha hb hn).1 (heavy_prob_nonneg ha hb hn)
    (w:=fun z => qRad ‖z‖) (by unfold qRad; fun_prop) (fun _ => q_rad_range (norm_nonneg _))
  obtain ⟨hl,hL⟩ := lower_projected hn
  obtain ⟨hu,hU⟩ := upper_projected hn
  have h₁ := integral_mono_ae (hl.const_mul (tangent a/π^2)) hi
    (momentum_ne_zero.mono fun _ hz => (heavy_density_comparison ha hb hn hz).1)
  have h₂ := integral_mono_ae hi (hu.const_mul (tangent a/π^2))
    (momentum_ne_zero.mono fun _ hz => (heavy_density_comparison ha hb hn hz).2)
  rw [integral_const_mul,hL] at h₁
  rw [integral_const_mul,hU] at h₂
  exact ⟨(le_of_eq (by field_simp; ring)).trans h₁,h₂.trans (le_of_eq (by field_simp; ring))⟩

theorem heavy_reciprocal_law (ha : 0 < a) (hb : a < 1) (he : angularNorm a = 1)
    (hn : ‖n‖ = 1) : ReciprocalLaw (heavyProb a n) := by
  refine ⟨heavy_prob_nonneg ha hb hn,(heavy_prob_integral ha hb hn).2.trans he,
    fun _ hz => heavy_kelvin _ _ hz,?_⟩
  have ht : 0 < tangent a := by
    have h : 0 < 1-a^2 := by nlinarith
    unfold tangent
    positivity
  have hr := root_r_bound ht ((norm_eq_row ha hb).symm.trans he)
  obtain ⟨hl,hu⟩ := heavy_moment_interval ha hb hn
  refine ⟨le_trans ?_ hl,hu.trans ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have hs := mul_le_mul_of_nonneg_right hr.1 (sub_nonneg.mpr pi_gt_three.le)
    unfold low at hs
    linarith only [hs,pi_gt_d20]
  rw [div_le_iff₀ (by positivity)]
  have hs := hr.2
  unfold high at hs
  linarith only [hs,pi_gt_three]

end
end Stability
