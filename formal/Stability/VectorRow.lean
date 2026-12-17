import Stability.TrimerParameter

/-! The first moment of a translated three-dimensional kernel. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

lemma fifth_first_moment {d : ℝ} (hd : 0 < d) {n : Momentum} (hn : ‖n‖ = 1) :
    Integrable (fun z => ⟪n,z⟫*fifthDensity d z) ∧ (∫ z, ⟪n,z⟫*fifthDensity d z) = 0 := by
  have hp := Real.sqrt_pos.mpr hd
  have hi : Integrable (fun z => ⟪n,z⟫*fifthDensity d z) := by
    apply (resolvent_integral hp.le hp).1.mono'
    · apply Measurable.aestronglyMeasurable
      unfold fifthDensity fifthRadial; fun_prop
    filter_upwards with z
    have hh : |⟪n,z⟫| ≤ √(‖z‖^2+d) := by
      have h := abs_real_inner_le_norm n z
      rw [hn,one_mul] at h
      apply h.trans
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      linarith
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ fifthDensity d z by
      unfold fifthDensity fifthRadial; positivity)]
    apply (mul_le_mul_of_nonneg_right hh (by unfold fifthDensity fifthRadial; positivity)).trans_eq
    unfold fifthDensity fifthRadial resolventProduct
    rw [Real.sq_sqrt hd.le]
    have he : 0 < ‖z‖^2+d := by positivity
    field_simp
    rw [show (√(‖z‖^2+d))^4 = (‖z‖^2+d)^2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt he.le]]
  refine ⟨hi,?_⟩
  have he := integral_neg_eq_self (fun z => ⟪n,z⟫*fifthDensity d z) volume
  simp only [inner_neg_right,fifthDensity,norm_neg,neg_mul,integral_neg] at he
  unfold fifthDensity
  linarith

lemma translated_first_moment {d : ℝ} (hd : 0 < d) {n : Momentum} (hn : ‖n‖ = 1)
    (c : ℝ) : (∫ z, ⟪n,z⟫*fifthDensity d (z+c • n)) = -c*(4*π/(3*d)) := by
  have he : (fun z => ⟪n,z⟫*fifthDensity d (z+c • n)) =
      fun z => ⟪n,z+c • n⟫*fifthDensity d (z+c • n) - c*fifthDensity d (z+c • n) := by
    funext z
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]; ring
  obtain ⟨hi,hv⟩ := fifth_first_moment hd hn
  obtain ⟨hj,hw⟩ := fifth_integral hd
  rw [he,integral_sub (hi.comp_add_right _) ((hj.comp_add_right _).const_mul c),
    integral_const_mul,integral_add_right_eq_self (fun z => ⟪n,z⟫*fifthDensity d z),
    integral_add_right_eq_self (fifthDensity d),hv,hw]
  ring

def rowDenom (a : ℝ) (n z : Momentum) := 1+‖z‖^2+2*a*⟪n,z⟫

def trimerRowDensity (a : ℝ) (n z : Momentum) :=
  -⟪n,z⟫*(1/(‖z‖^3*rowDenom a n z))

lemma row_denom_lower {a : ℝ} (ha : 0 < a) {n : Momentum} (hn : ‖n‖ = 1)
    (z : Momentum) : (1-a)*(1+‖z‖^2) ≤ rowDenom a n z := by
  have hh := abs_real_inner_le_norm n z
  rw [hn,one_mul,abs_le] at hh
  unfold rowDenom
  nlinarith [mul_le_mul_of_nonneg_left hh.1 ha.le,mul_nonneg ha.le (sq_nonneg (‖z‖-1))]

lemma row_denom_pos {a : ℝ} (ha : 0 < a) (hb : a < 1) {n : Momentum}
    (hn : ‖n‖ = 1) (z : Momentum) : 0 < rowDenom a n z :=
  (mul_pos (sub_pos.mpr hb) (by positivity)).trans_le (row_denom_lower ha hn z)

lemma trimer_row_integrable {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {n : Momentum} (hn : ‖n‖ = 1) : Integrable (trimerRowDensity a n) := by
  apply ((resolvent_integral (le_refl (0:ℝ)) zero_lt_one).1.const_mul (1/(1-a))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold trimerRowDensity rowDenom; fun_prop
  filter_upwards [momentum_ne_zero] with z hz
  have hp := norm_pos_iff.mpr hz
  have hq := row_denom_pos ha hb hn z
  have hh := abs_real_inner_le_norm n z
  rw [hn,one_mul] at hh
  have ht := sub_pos.mpr hb
  unfold trimerRowDensity resolventProduct
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/(‖z‖^3*rowDenom a n z))]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  norm_num
  field_simp
  linarith [row_denom_lower ha hn z]


end
end Stability
