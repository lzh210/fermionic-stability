import Stability.Resolvent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Elementary Laplace and heat-kernel integrals used in mass interpolation
and in the positivity of the exchange kernels. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

def heat (x t : ℝ) := exp (-x*t)
def timeMeasure : Measure ℝ := volume.restrict (Ioi 0)
instance : SigmaFinite timeMeasure := by unfold timeMeasure; infer_instance

lemma time_positive : ∀ᵐ t ∂timeMeasure, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

lemma heat_laplace {x : ℝ} (hx : 0 < x) :
    Integrable (heat x) timeMeasure ∧ (∫ t, heat x t ∂timeMeasure) = 1/x := by
  refine ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0,?_⟩
  unfold heat timeMeasure
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0]
  simp

def heatPacket (A : ℝ) (h : Momentum) (t : ℝ) (p : Momentum) :=
  heat (‖p-h‖^2+A^2) t

lemma heat_gaussian_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : Momentum => heat (‖p‖^2) t) := by
  have hp : 0 < √(2/t) := by positivity
  apply ((resolvent_integral hp.le hp).1.const_mul ((2/t)^2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold heat; fun_prop
  filter_upwards with p
  have hs := Real.add_one_le_exp (‖p‖^2*t/2)
  unfold heat resolventProduct
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),neg_mul,exp_neg,
    Real.sq_sqrt (by positivity), show ‖p‖^2*t = ‖p‖^2*t/2 + ‖p‖^2*t/2 by ring,
    exp_add]
  field_simp
  rw [← mul_pow]
  gcongr
  linarith

lemma heat_origin_integrable (A : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (heatPacket A 0 t) := by
  have hi := (heat_gaussian_integrable ht).mul_const (exp (-(A^2)*t))
  have he : heatPacket A 0 t = fun p => heat (‖p‖^2) t * exp (-(A^2)*t) := by
    funext p
    simp only [heatPacket,sub_zero,heat,← exp_add]
    congr 1
    ring
  rw [he]
  exact hi

lemma heat_packet_integrable (A : ℝ) (h : Momentum) {t : ℝ} (ht : 0 < t) :
    Integrable (heatPacket A h t) := by
  simpa only [heatPacket,sub_zero] using (heat_origin_integrable A ht).comp_sub_right h

lemma heat_packet_integral (A t : ℝ) (h : Momentum) :
    (∫ p, heatPacket A h t p) = ∫ p, heatPacket A 0 t p := by
  simpa only [heatPacket,sub_zero] using integral_sub_right_eq_self
    (heatPacket A 0 t) h (μ:=volume)

lemma heat_integral_positive {t : ℝ} (ht : 0 < t) :
    0 < ∫ p, heatPacket 0 0 t p := by
  apply integral_pos_of_integrable_nonneg_nonzero (x:=0) _ (heat_origin_integrable _ ht)
  · exact fun _ => (exp_pos _).le
  · exact (exp_pos _).ne'
  · unfold heatPacket heat
    fun_prop

def affineGap (θ x y z : ℝ) := θ*x + (1-θ)*y - z

lemma heat_jensen {x y z θ t : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (hz : θ*x + (1-θ)*y ≤ z) (ht : 0 ≤ t) :
    0 ≤ affineGap θ (heat x t) (heat y t) (heat z t) := by
  have hv := convexOn_exp.2 (mem_univ (-x*t)) (mem_univ (-y*t)) hθ.1
    (sub_nonneg.mpr hθ.2) (by ring)
  simp only [smul_eq_mul] at hv
  apply sub_nonneg.mpr
  exact (exp_le_exp.mpr (show -z*t ≤ θ*(-x*t)+(1-θ)*(-y*t) by
    linarith [mul_le_mul_of_nonneg_right hz ht])).trans hv

lemma affine_gap_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x y z : X → ℝ} (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ)
    (θ : ℝ) :
    Integrable (fun p => affineGap θ (x p) (y p) (z p)) μ ∧
    (∫ p, affineGap θ (x p) (y p) (z p) ∂μ) =
      affineGap θ (∫ p, x p ∂μ) (∫ p, y p ∂μ) (∫ p, z p ∂μ) := by
  let h := (hx.const_mul θ).add (hy.const_mul (1-θ))
  refine ⟨h.sub hz,?_⟩
  unfold affineGap
  rw [integral_sub (f:=fun p => θ*x p+(1-θ)*y p) h hz,
    integral_add (hx.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul]

lemma laplace_gap {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (θ : ℝ) :
    Integrable (fun t => affineGap θ (heat x t) (heat y t) (heat z t)) timeMeasure ∧
    (∫ t, affineGap θ (heat x t) (heat y t) (heat z t) ∂timeMeasure) =
       affineGap θ (1/x) (1/y) (1/z) := by
  obtain ⟨hi,hx'⟩ := heat_laplace hx
  obtain ⟨hj,hy'⟩ := heat_laplace hy
  obtain ⟨hk,hz'⟩ := heat_laplace hz
  simpa only [hx',hy',hz'] using affine_gap_integral hi hj hk θ

end
end Stability
