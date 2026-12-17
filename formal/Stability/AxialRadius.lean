import Stability.Momentum
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The transverse Jacobian with a fixed axial coordinate.
We work with nonnegative Lebesgue integrals to avoid assuming convergence. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 510000

def cylinderRadius (t r : ℝ) := √(r^2-t^2)

lemma cylinder_gap {r t : ℝ} (hr : |t| < r) : 0 < r^2-t^2 :=
  sub_pos.mpr (sq_lt_sq.mpr (hr.trans_le (le_abs_self _)))

lemma cylinder_spec {r t : ℝ} (hr : |t| < r) :
    0 < cylinderRadius t r ∧ √(t^2+cylinderRadius t r ^2) = r := by
  have hd := cylinder_gap hr
  unfold cylinderRadius
  refine ⟨sqrt_pos.mpr hd,?_⟩
  rw [sq_sqrt hd.le,add_sub_cancel,Real.sqrt_sq ((abs_nonneg _).trans hr.le)]

lemma cylinder_deriv (t : ℝ) :
    ∀ r ∈ Ioi |t|, HasDerivWithinAt (cylinderRadius t)
       (r/cylinderRadius t r) (Ioi |t|) r := by
  intro r hr
  have h := (((hasDerivAt_pow 2 r).sub_const (t^2)).sqrt (cylinder_gap hr).ne')
  change HasDerivWithinAt (fun x => √(x^2-t^2)) (r/√(r^2-t^2)) _ _
  convert h.hasDerivWithinAt using 1
  norm_num
  ring

lemma cylinder_map (t : ℝ) :
    InjOn (cylinderRadius t) (Ioi |t|) ∧ cylinderRadius t '' (Ioi |t|) = Ioi 0 := by
  constructor
  · intro x hx y hy he
    rw [← (cylinder_spec hx).2,he,(cylinder_spec hy).2]
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact (cylinder_spec hr).1
  intro hx
  change 0 < x at hx
  refine ⟨√(t^2+x^2),?_,?_⟩
  · rw [mem_Ioi,← Real.sqrt_sq_eq_abs,Real.sqrt_lt_sqrt_iff (by positivity)]
    linarith [sq_pos_of_pos hx]
  unfold cylinderRadius
  rw [sq_sqrt (by positivity),add_sub_cancel_left,Real.sqrt_sq hx.le]

lemma cylinder_change (t : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (2*π*v) * g (√(t^2+v^2))) =
    ∫⁻ r in Ioi |t|, ENNReal.ofReal (2*π*r) * g r := by
  rw [← (cylinder_map t).2,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (cylinder_deriv t)
      (cylinder_map t).1]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hv := (cylinder_spec hr).1
  have hp : 0 < r := (abs_nonneg _).trans_lt hr
  dsimp only
  rw [(cylinder_spec hr).2,abs_of_pos (div_pos hp hv),← mul_assoc,
    ← ENNReal.ofReal_mul (div_pos hp hv).le,
    show r / cylinderRadius t r * (2*π*cylinderRadius t r) = 2*π*r by field_simp]

lemma plane_radius_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : Plane, f (square2 z)) =
    ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (2*π*v) * f (v^2) := by
  rw [← lintegral_comp_polarCoord_symm (fun z => f (square2 z)),polarCoord_target,
    Measure.volume_eq_prod,← Measure.prod_restrict]
  have he (z : Plane) : square2 (polarCoord.symm z) = z.1^2 := by
    simp only [polarCoord_symm_apply,square2,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  simp_rw [he,smul_eq_mul]
  rw [lintegral_prod _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards with v
  rw [setLIntegral_const,Real.volume_Ioo,show π- -π=2*π by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π)]
  ac_rfl

theorem axial_transverse (t : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z : Plane, g (√(t^2+square2 z))) =
      ∫⁻ r in Ioi |t|, ENNReal.ofReal (2*π*r)*g r := by
  rw [plane_radius_lintegral (f:=fun w => g (√(t^2+w))) (by fun_prop),cylinder_change]

end
end Stability
