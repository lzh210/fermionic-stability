import Stability.Plane

/-! An estimate on the spatial integral in Appendix D. The Feynman
identity is needed only away from the singleton z = h. Integrability of
the joint integrand is proved before applying Fubini's theorem. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 1200000

def contactLight (h z : Space3) :=
  |z.1| / ((1+square3 z)^2 * square3 (z-h))

def lightJoint (h : Space3) (t : ℝ) (z : Space3) :=
  |z.1| * (2*t/(t*(1+square3 z)+(1-t)*square3 (z-h))^3)

lemma first_axis_bound (h : Space3) : |h.1| ∈ Icc (0:ℝ) (√(square3 h)) := by
  refine ⟨abs_nonneg _, ?_⟩
  rw [Real.le_sqrt (abs_nonneg _) (square3_nonneg h),sq_abs]
  exact le_add_of_nonneg_right (square2_nonneg h.2)

lemma joint_first_integral (h : Space3) :
    (fun z => ∫ t in Ioc (0:ℝ) 1, lightJoint h t z) =ᵐ[volume] contactLight h := by
  have he : ∀ᵐ z : Space3, z ≠ h := by
    rw [ae_iff,Measure.volume_eq_prod ℝ Plane,Measure.volume_eq_prod ℝ ℝ]
    simp
  filter_upwards [he] with z hz
  have ha : 0 < 1+square3 z := by have := square3_nonneg z; positivity
  have hb := square3_pos (sub_ne_zero.mpr hz)
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  unfold lightJoint contactLight
  rw [intervalIntegral.integral_const_mul,feynman_identity ha hb]
  ring

lemma joint_translation (h z : Space3) (t : ℝ) :
    let d := t*(1+(1-t)*square3 h)
    lightJoint h t (z+(1-t) • h) = 2*t*linearCube ((1-t)*h.1) d z := by
  have he : t*(1+square3 (z+(1-t) • h))+(1-t)*square3 (z+(1-t) • h-h)
      = square3 z + t*(1+(1-t)*square3 h) := by
    simp only [square2,square3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    ring
  dsimp only [lightJoint,linearCube]
  rw [he]
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  ring

lemma joint_second_integral (h : Space3) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ z, lightJoint h t z) = π*feynIntegrand (square3 h) |h.1| t := by
  let d := t*(1+(1-t)*square3 h)
  have hp := ht.1
  have hn := sub_nonneg.mpr ht.2
  have hx := square3_nonneg h
  have hd : 0 < d := by unfold d; positivity
  have he : (fun z => lightJoint h t (z+(1-t) • h)) =
      fun z => 2*t*linearCube ((1-t)*h.1) d z := funext (fun z => joint_translation h z t)
  haveI : (volume : Measure Space3).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod ℝ Plane,Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hs := integral_add_left_eq_self (μ:=volume) (lightJoint h t) ((1-t) • h)
  simp only [add_comm ((1-t) • h)] at hs
  rw [← hs, he,integral_const_mul,
      linear_cube_integral hd]
  let q := (1-t)*h.1/√d
  have hr : feynR (square3 h) |h.1| t = |q| := by
    unfold q d feynR
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_mul,abs_of_nonneg hn]
  have ha : |q| *arctan |q| = q*arctan q := by
    rcases le_total 0 q with hq|hq
    · rw [abs_of_nonneg hq]
    rw [abs_of_nonpos hq,arctan_neg,neg_mul_neg]
  rw [feynIntegrand,hr,ha]
  unfold q d
  field_simp

lemma joint_integrable (h : Space3) :
    Integrable (Function.uncurry (lightJoint h))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
  have ht : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) 1)), t ∈ Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hx := square3_nonneg h
  apply prod_nonneg_integrable
  · unfold Function.uncurry lightJoint square3 square2
    fun_prop
  · filter_upwards [ht] with t h₀
    intro z
    have hp := h₀.1
    have hn := sub_nonneg.mpr h₀.2
    have hv := square3_nonneg z
    have hw := square3_nonneg (z-h)
    unfold lightJoint
    positivity
  · filter_upwards [ht] with t h₀
    apply positive_integral_integrable
    rw [joint_second_integral h h₀,feynIntegrand]
    have hp := h₀.1
    have hn := sub_nonneg.mpr h₀.2
    have := linear_line_positive (feynR (square3 h) |h.1| t)
    positivity
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (feyn_integrable hx (first_axis_bound h))
    apply (Integrable.const_mul hi π).congr
    filter_upwards [ht] with t h₀
    exact (joint_second_integral h h₀).symm

theorem light_convolution_integral (h : Space3) :
    Integrable (contactLight h) ∧
    (∫ z, contactLight h z) = π*(∫ t in (0:ℝ)..1, feynIntegrand (square3 h) |h.1| t) := by
  have hInt := joint_integrable h
  refine ⟨hInt.integral_prod_right.congr (joint_first_integral h),?_⟩
  rw [← integral_congr_ae (joint_first_integral h),← integral_integral_swap hInt,
      ← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => joint_second_integral h ht)

theorem light_convolution_bound {h : Space3} {l : ℝ} (hl : 0 ≤ l)
    (hx : 30*square3 h ≤ 1-l^2) :
    l * (∫ z, contactLight h z) ≤ π * (126/125) := by
  rw [(light_convolution_integral h).2,mul_left_comm]
  have hi := light_feynman (square3_nonneg h) (first_axis_bound h) hl hx
  exact mul_le_mul_of_nonneg_left (hi.trans (by norm_num)) pi_pos.le

end
end Stability

