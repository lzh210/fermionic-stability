import Stability.Separation
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy bounds in a form that includes absolute convergence. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 630000

lemma quadratic_minorant {A B z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : z^2 ≤ A*B) (t : ℝ) : 2*t*z ≤ t^2*A+B := by
  rcases hA.eq_or_lt with h|h
  · rw [← h,zero_mul] at hz
    have : z = 0 := by nlinarith
    simp [this,← h,hB]
  apply le_of_mul_le_mul_left _ h
  linarith only [hz,sq_nonneg (A*t-z)]

lemma discriminant_bound {A B z : ℝ} (h : ∀ t : ℝ, 2*t*z ≤ t^2*A+B) : z^2 ≤ A*B := by
  have hh := discrim_le_zero (a:=A) (b:=-2*z) (c:=B) (fun t => by linarith only [h t])
  rw [discrim] at hh
  linarith

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {A B : X → ℝ}

theorem integral_quadratic (hm : AEStronglyMeasurable f μ)
    (hA : Integrable A μ) (hB : Integrable B μ)
    (h : ∀ᵐ p ∂μ, 0 ≤ A p ∧ 0 ≤ B p ∧ ‖f p‖^2 ≤ A p*B p) :
    Integrable f μ ∧ ‖∫ p, f p ∂μ‖^2 ≤ (∫ p, A p ∂μ)*(∫ p, B p ∂μ) := by
  have hv (t : ℝ) : ∀ᵐ p ∂μ, 2*t*‖f p‖ ≤ t^2*A p+B p :=
    h.mono fun _ hp => quadratic_minorant hp.1 hp.2.1 hp.2.2 t
  have hf := (hA.add hB).mono' hm (by
    filter_upwards [hv 1] with p hp
    rw [Pi.add_apply]
    linarith [norm_nonneg (f p)])
  refine ⟨hf,(pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_⟩
  apply discriminant_bound
  intro t
  have ht := integral_mono_ae (hf.norm.const_mul (2*t)) ((hA.const_mul (t^2)).add hB) (hv t)
  rw [integral_const_mul,integral_add' (hA.const_mul _) hB,integral_const_mul] at ht
  exact ht

theorem integral_product {g : X → ℝ} (hg : Measurable g) (hf : AEStronglyMeasurable f μ)
    (hA : Integrable (fun x => g x^2) μ) (hB : Integrable (fun x => ‖f x‖^2) μ) :
    Integrable (fun x => g x • f x) μ ∧ ‖∫ x, g x • f x ∂μ‖^2 ≤
      (∫ x, g x^2 ∂μ)*(∫ x, ‖f x‖^2 ∂μ) := by
  apply integral_quadratic _ hA hB
  · filter_upwards with x
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact ⟨sq_nonneg _,sq_nonneg _,le_rfl⟩
  exact hg.aestronglyMeasurable.smul hf

end
end Stability
