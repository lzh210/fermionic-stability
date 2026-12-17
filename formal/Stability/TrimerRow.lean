import Stability.VectorRow

/-! Direct evaluation of the vector trimer row by a single Feynman
parameter. Absolute convergence justifies the change in integration order. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 950000

def projectedParam (a : ℝ) (n z : Momentum) (t : ℝ) :=
  -⟪n,z⟫*trimerParam (‖z‖^2) (rowDenom a n z) t

def trimerFactor (a t : ℝ) := 1-a^2+a^2*t^2

lemma trimer_factor_pos {a : ℝ} (ha : 0 < a) (hb : a < 1) (t : ℝ) :
    0 < trimerFactor a t := by
  unfold trimerFactor
  have : 0 < 1-a^2 := by nlinarith
  positivity

lemma trimer_param_square {n : Momentum} (hn : ‖n‖ = 1) (a t : ℝ) (z : Momentum) :
    t^2*‖z‖^2 + (1-t^2)*rowDenom a n z =
      ‖z+((1-t^2)*a) • n‖^2 + (1-t^2)*trimerFactor a t := by
  rw [norm_add_sq_real,norm_smul,real_inner_smul_right,hn,mul_one,Real.norm_eq_abs,
    sq_abs,real_inner_comm n z]
  unfold rowDenom trimerFactor
  ring

lemma trimer_param_slice {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {n : Momentum} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ z, projectedParam a n z t) = 4*π*a*t^2/trimerFactor a t := by
  let c := (1-t^2)*a
  let d := (1-t^2)*trimerFactor a t
  have hp : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hq := trimer_factor_pos ha hb t
  have hd : 0 < d := mul_pos hp hq
  have he : (fun z => projectedParam a n z t) =
      fun z => -(3*t^2)*(⟪n,z⟫*fifthDensity d (z+c • n)) := by
    funext z
    rw [projectedParam,trimerParam,trimer_param_square hn]
    unfold fifthDensity fifthRadial c d
    ring
  rw [he,integral_const_mul,translated_first_moment hd hn c]
  unfold c d
  field_simp

lemma trimer_param_at {a : ℝ} (ha : 0 < a) (hb : a < 1) {n : Momentum} (hn : ‖n‖ = 1)
    {z : Momentum} (hz : z ≠ 0) :
    IntegrableOn (projectedParam a n z) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, projectedParam a n z t) = trimerRowDensity a n z ∧
    (∫ t in Ioo (0:ℝ) 1, ‖projectedParam a n z t‖) = ‖trimerRowDensity a n z‖ := by
  obtain ⟨hi,hv⟩ := trimer_parameter_integral (show 0 < ‖z‖^2 by positivity)
    (row_denom_pos ha hb hn z)
  rw [Real.sqrt_sq (norm_nonneg _)] at hv
  refine ⟨hi.const_mul _,?_,?_⟩
  · unfold projectedParam trimerRowDensity
    rw [integral_const_mul,hv]
  have he (t : ℝ) : ‖projectedParam a n z t‖ =
      |⟪n,z⟫| *trimerParam (‖z‖^2) (rowDenom a n z) t := by
    rw [projectedParam,Real.norm_eq_abs,abs_mul,abs_neg,
      abs_of_nonneg (show 0 ≤ trimerParam _ _ _ by unfold trimerParam; positivity)]
  simp_rw [he]
  rw [integral_const_mul,hv,trimerRowDensity,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_nonneg (show 0 ≤ 1/(‖z‖^3*rowDenom a n z) from
      one_div_nonneg.mpr (mul_nonneg (by positivity) (row_denom_pos ha hb hn z).le))]

theorem trimer_row_reduction {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {n : Momentum} (hn : ‖n‖ = 1) :
    (∫ z, trimerRowDensity a n z) = ∫ t in Ioo (0:ℝ) 1, 4*π*a*t^2/trimerFactor a t := by
  have hm : Measurable (Function.uncurry (projectedParam a n)) := by
    unfold Function.uncurry projectedParam trimerParam rowDenom
    fun_prop
  have hi : Integrable (Function.uncurry (projectedParam a n))
      (volume.prod (volume.restrict (Ioo 0 1))) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨momentum_ne_zero.mono fun z hz => (trimer_param_at ha hb hn hz).1,?_⟩
    apply (trimer_row_integrable ha hb hn).norm.congr
    exact momentum_ne_zero.mono fun z hz => (trimer_param_at ha hb hn hz).2.2.symm
  have he : trimerRowDensity a n =ᵐ[volume] fun z =>
      ∫ t in Ioo (0:ℝ) 1, projectedParam a n z t :=
    momentum_ne_zero.mono fun z hz => (trimer_param_at ha hb hn hz).2.1.symm
  rw [integral_congr_ae he,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact trimer_param_slice ha hb hn ht


lemma vector_row_scalar {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    (∫ t in Ioo (0:ℝ) 1, 4*π*a*t^2/trimerFactor a t) =
      4*π/a*(1-√(1-a^2)/a*arctan (a/√(1-a^2))) := by
  let d := √(1-a^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have he : d^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  let f := fun t => 4*π/a*(t-d/a*arctan (a*t/d))
  have der (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (4*π*a*t^2/trimerFactor a t) t := by
    have ht := hasDerivAt_id' t
    have h := (ht.sub (((hasDerivAt_arctan (a*t/d)).comp t
      ((ht.const_mul a).div_const d)).const_mul (d/a))).const_mul (4*π/a)
    have hf : trimerFactor a t = d^2+(a*t)^2 := by unfold trimerFactor; rw [he]; ring
    unfold f
    convert h using 1
    norm_num
    rw [hf]
    field_simp
    ring
  have hi : ContinuousOn (fun t => 4*π*a*t^2/trimerFactor a t) (uIcc 0 1) :=
    ContinuousOn.div (by fun_prop) (by unfold trimerFactor; fun_prop)
      (fun t _ => (trimer_factor_pos ha hb t).ne')
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der hi.intervalIntegrable]
  simp [f,d]

theorem vector_row_identity {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {n : Momentum} (hn : ‖n‖ = 1) :
    (∫ z, trimerRowDensity a n z) = 2*π^2*√(1-a^2)*angularNorm a := by
  rw [trimer_row_reduction ha hb hn,vector_row_scalar ha hb,norm_eq_row ha hb,row,tangent]
  have hd : 0 < 1-a^2 := by nlinarith
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

end
end Stability
