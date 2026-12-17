import Stability.TrimerBand

/-! Finite annular charges. The weight is the common factor in the
three Cartesian components of the vector-valued test function. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

def shellWeight (L U : ℝ) : Momentum → ℝ :=
  (annulus L U).indicator (fun p => (‖p‖^3)⁻¹)

lemma shell_weight_nonneg (L U : ℝ) (p : Momentum) : 0 ≤ shellWeight L U p :=
  Set.indicator_nonneg (fun p _ => by positivity) _

lemma shell_weight_measurable (L U : ℝ) : Measurable (shellWeight L U) :=
  Measurable.indicator (by fun_prop) (measurable_annulus L U)

lemma shell_weight_on {L U : ℝ} {p : Momentum} (hp : p ∈ annulus L U) :
    shellWeight L U p = (‖p‖^3)⁻¹ :=
  Set.indicator_of_mem hp _

lemma shell_weight_off {L U : ℝ} {p : Momentum} (hp : p ∉ annulus L U) :
    shellWeight L U p = 0 :=
  Set.indicator_of_notMem hp _

theorem shell_weight_integral {L U : ℝ} (hl : 0 < L) (hu : L < U) :
    Integrable (shellWeight L U) ∧ (∫ p, shellWeight L U p) = 4*π*log (U/L) := by
  let f := (Icc L U).indicator (fun x : ℝ => (x^3)⁻¹)
  have he : shellWeight L U = fun p => f ‖p‖ := by
    funext p
    simp [shellWeight,annulus,f,Set.indicator]
  have hh : (fun x => x^2*f x) = (Icc L U).indicator (fun x : ℝ => x⁻¹) := by
    funext x
    by_cases h : x ∈ Icc L U
    · have hx := hl.trans_le h.1
      simp only [f,Set.indicator_of_mem h]
      field_simp
    simp [f,h]
  have hv : (∫ p, shellWeight L U p) = 4*π*log (U/L) := by
    rw [he,momentum_radial f,hh,setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (show Icc L U ⊆ Ioi 0 from fun _ hx => hl.trans_le hx.1),
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu.le,
      integral_inv_of_pos hl (hl.trans hu)]
  have hp := Real.log_pos ((one_lt_div hl).mpr hu)
  exact ⟨positive_integral_integrable (by rw [hv]; positivity),hv⟩

def trimerKinetic (a : ℝ) (p t : Momentum) :=
  ‖p‖^2+‖t‖^2+2*a*⟪p,t⟫

def trimerGain (a R : ℝ) (x : Momentum × Momentum) :=
  -⟪x.1,x.2⟫*shellWeight 1 R x.1*shellWeight 1 R x.2 / trimerKinetic a x.1 x.2

lemma twice_dot_le (p t : Momentum) : 2*|⟪p,t⟫| ≤ ‖p‖^2+‖t‖^2 := by
  nlinarith [abs_real_inner_le_norm p t,sq_nonneg (‖p‖-‖t‖)]

lemma trimer_kinetic_lower {a : ℝ} (ha : 0 < a) (p t : Momentum) :
    (1-a)*(‖p‖^2+‖t‖^2) ≤ trimerKinetic a p t := by
  unfold trimerKinetic
  nlinarith [mul_le_mul_of_nonneg_left (twice_dot_le p t) ha.le,
    mul_le_mul_of_nonneg_left (neg_le_abs ⟪p,t⟫) ha.le]

lemma gain_majorant {b e : ℝ} (hb : 0 < b) (R : ℝ) (p t : Momentum)
    (h : b*(‖p‖^2+‖t‖^2) ≤ e) :
    ‖-⟪p,t⟫*shellWeight 1 R p*shellWeight 1 R t/e‖ ≤
      1/(2*b)*(shellWeight 1 R p*shellWeight 1 R t) := by
  have hp := shell_weight_nonneg 1 R p
  have ht := shell_weight_nonneg 1 R t
  have hn : 0 ≤ e := (by positivity : 0 ≤ b*(‖p‖^2+‖t‖^2)).trans h
  rcases hn.eq_or_lt with he|he
  · rw [← he,div_zero,norm_zero]; positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos he,abs_mul,abs_mul,abs_neg,
    abs_of_nonneg hp,abs_of_nonneg ht]
  have hh : |⟪p,t⟫| / e ≤ 1/(2*b) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left (twice_dot_le p t) hb.le]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hh (mul_nonneg hp ht))

lemma trimer_gain_measurable (a R : ℝ) : Measurable (trimerGain a R) := by
  have := shell_weight_measurable 1 R
  unfold trimerGain trimerKinetic
  fun_prop

lemma trimer_gain_integrable {a R : ℝ} (ha : 0 < a) (hb : a < 1) (hR : 1 < R) :
    Integrable (trimerGain a R) := by
  have hi := (shell_weight_integral zero_lt_one hR).1
  rw [Measure.volume_eq_prod]
  apply ((hi.mul_prod hi).const_mul (1/(2*(1-a)))).mono'
    (trimer_gain_measurable _ _).aestronglyMeasurable
  exact Eventually.of_forall fun x => gain_majorant (sub_pos.mpr hb) R x.1 x.2
    (trimer_kinetic_lower ha x.1 x.2)

lemma shell_rescale {p : Momentum} (hp : p ≠ 0) (R : ℝ) (z : Momentum) :
    shellWeight 1 R (‖p‖ • z) =
      (‖p‖^3)⁻¹*shellWeight (‖p‖⁻¹) (R/‖p‖) z := by
  have hh := norm_pos_iff.mpr hp
  have he : ‖p‖ • z ∈ annulus 1 R ↔ z ∈ annulus ‖p‖⁻¹ (R/‖p‖) := by
    simp only [annulus,mem_setOf_eq,norm_smul,Real.norm_of_nonneg hh.le,← one_div,
      le_div_iff₀ hh,div_le_iff₀ hh,mul_comm ‖p‖ ‖z‖]
  by_cases h : z ∈ annulus ‖p‖⁻¹ (R/‖p‖)
  · rw [shell_weight_on (he.mpr h),shell_weight_on h,norm_smul,Real.norm_of_nonneg hh.le,
      mul_pow,mul_inv]
  rw [shell_weight_off (mt he.mp h),shell_weight_off h,mul_zero]

def direction (p : Momentum) := ‖p‖⁻¹ • p

lemma norm_direction {p : Momentum} (hp : p ≠ 0) : ‖direction p‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hp)]

lemma trimer_kinetic_scale {p : Momentum} (hp : p ≠ 0) (a : ℝ) (z : Momentum) :
    trimerKinetic a p (‖p‖ • z) = ‖p‖^2*rowDenom a (direction p) z := by
  unfold trimerKinetic rowDenom direction
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),real_inner_smul_right,real_inner_smul_left]
  field_simp


lemma trimer_gain_scale {p : Momentum} (hp : p ≠ 0) (a R : ℝ) (z : Momentum) :
    trimerGain a R (p,‖p‖ • z) = shellWeight 1 R p*(‖p‖^3)⁻¹*
      (annulus ‖p‖⁻¹ (R/‖p‖)).indicator (trimerRowDensity a (direction p)) z := by
  dsimp only [trimerGain]
  rw [trimer_kinetic_scale hp,shell_rescale hp,real_inner_smul_right]
  by_cases h : z ∈ annulus ‖p‖⁻¹ (R/‖p‖)
  · rw [shell_weight_on h,Set.indicator_of_mem h,trimerRowDensity,
      show ⟪direction p,z⟫ = ‖p‖⁻¹ * ⟪p,z⟫ by rw [direction,real_inner_smul_left]]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  rw [shell_weight_off h,Set.indicator_of_notMem h]; ring

lemma trimer_gain_row {p : Momentum} (hp : p ≠ 0) (a R : ℝ) :
    (∫ t, trimerGain a R (p,t)) = shellWeight 1 R p*annRow a (direction p) ‖p‖⁻¹ (R/‖p‖) := by
  have hv := Measure.integral_comp_smul_of_nonneg volume (fun t => trimerGain a R (p,t)) ‖p‖
    (hR:=norm_nonneg p)
  simp only [Momentum,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] at hv
  simp_rw [trimer_gain_scale hp] at hv
  rw [integral_const_mul,integral_indicator (measurable_annulus _ _)] at hv
  apply mul_left_cancel₀ (show (‖p‖^3)⁻¹ ≠ 0 by positivity)
  rw [← hv]
  unfold annRow
  ring

lemma trimer_gain_lower {p : Momentum} {a R M : ℝ} (hp : p ≠ 0)
    (ha : 0 < a) (hb : a < 1) (hM : 1 < M) :
    shellWeight M (R/M) p*annRow a axis M⁻¹ M ≤ ∫ t, trimerGain a R (p,t) := by
  have hn := norm_direction hp
  rw [trimer_gain_row hp,ann_row_rotation _ hn]
  by_cases h : p ∈ annulus M (R/M)
  · have hx := hM.trans_le h.1
    have hm := zero_lt_one.trans hM
    have hl : p ∈ annulus 1 R := ⟨hx.le,
      (le_mul_of_one_le_right (norm_nonneg _) hM.le).trans ((le_div_iff₀ hm).mp h.2)⟩
    rw [shell_weight_on h,shell_weight_on hl]
    refine mul_le_mul_of_nonneg_left (ann_row_mono ha hb norm_axis ?_ ?_) (by positivity)
    · exact inv_anti₀ hm h.1
    · rw [le_div_iff₀ (norm_pos_iff.mpr hp),mul_comm]
      exact (le_div_iff₀ hm).mp h.2
  rw [shell_weight_off h,zero_mul]
  exact mul_nonneg (shell_weight_nonneg _ _ _) (ann_row_nonneg ha hb norm_axis _ _)

lemma trimer_gain_bound {a R M : ℝ} (ha : 0 < a) (hb : a < 1) (hM : 1 < M)
    (hR : M^2 < R) :
    4*π*log ((R/M)/M)*annRow a axis M⁻¹ M ≤ ∫ x, trimerGain a R x := by
  have hm := zero_lt_one.trans hM
  have hr : 1 < R := by nlinarith
  have hi := trimer_gain_integrable ha hb hr
  rw [Measure.volume_eq_prod] at hi ⊢
  obtain ⟨hj,hv⟩ := shell_weight_integral hm ((lt_div_iff₀ hm).mpr (by nlinarith))
  rw [integral_prod _ hi,← hv,← integral_mul_const]
  exact integral_mono_ae (hj.mul_const _) hi.integral_prod_left
    (momentum_ne_zero.mono fun _ hp => trimer_gain_lower hp ha hb hM)

end
end Stability
