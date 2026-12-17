import Stability.Mirror
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Inversion in the unit sphere in momentum space. The measure
Jacobian is computed from the determinant of a scaled reflection. -/
open Real Set MeasureTheory Filter EuclideanGeometry
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def kelvin (x : Momentum) := inversion (0:Momentum) 1 x
def kelvinDerivative (x : Momentum) :=
  ((1/‖x‖)^2) • ((mirror x) : Momentum →L[ℝ] Momentum)

lemma kelvin_apply (x : Momentum) : kelvin x = (‖x‖^2)⁻¹ • x := by
  simp [kelvin,inversion]

lemma kelvin_norm (x : Momentum) : ‖kelvin x‖ = ‖x‖⁻¹ := by
  by_cases h : x = 0
  · simp [h,kelvin]
  rw [kelvin_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

lemma kelvin_derivative {x : Momentum} (h : x ≠ 0) :
    HasFDerivAt kelvin (kelvinDerivative x) x := by
  simpa only [kelvin,kelvinDerivative,mirror,dist_zero_right,sub_zero] using
    hasFDerivAt_inversion (R:=1) h

lemma kelvin_det (x : Momentum) : |(kelvinDerivative x).det| = (‖x‖^6)⁻¹ := by
  change |LinearMap.det (((1/‖x‖)^2) • (mirror x).toLinearMap)| = _
  rw [LinearMap.det_smul,mirror,Submodule.det_reflection,finrank_euclideanSpace,
    Fintype.card_fin,abs_mul,abs_pow,abs_pow,abs_pow]
  simp [abs_of_nonneg (norm_nonneg x),← pow_mul]

theorem kelvin_integral (f : Momentum → ℝ) :
    (∫ x, f x) = ∫ x, (‖x‖^6)⁻¹ * f (kelvin x) := by
  let S := ({0} : Set Momentum)ᶜ
  have hi : Function.Involutive kelvin := inversion_involutive _ one_ne_zero
  have hs : kelvin '' S = S := by
    ext x
    have hu : ∀ z, kelvin z ∈ S ↔ z ∈ S :=
      fun z => not_congr (inversion_eq_center one_ne_zero)
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (hu y).mpr hy
    intro hx
    exact ⟨kelvin x,(hu x).mpr hx,hi x⟩
  have hv := integral_image_eq_integral_abs_det_fderiv_smul volume
    (show MeasurableSet S from (measurableSet_singleton _).compl)
    (f:=kelvin) (f':=kelvinDerivative)
    (fun x hx => (kelvin_derivative hx).hasFDerivWithinAt) hi.injective.injOn f
  rw [hs] at hv
  simpa only [S,restrict_compl_singleton,kelvin_det,smul_eq_mul] using hv

lemma kelvin_pairing {P : Momentum → ℝ} (hp : ∀ x, x ≠ 0 →
    P (kelvin x) = ‖x‖^6 * P x) (w : ℝ → ℝ) :
    (∫ x, P x * w ‖x‖) = ∫ x, P x * w ‖x‖⁻¹ := by
  rw [kelvin_integral (fun x => P x * w ‖x‖)]
  apply integral_congr_ae
  filter_upwards [momentum_ne_zero] with x hx
  rw [hp x hx,kelvin_norm]
  field_simp

end
end Stability
