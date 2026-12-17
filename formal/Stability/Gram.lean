import Stability.SchurIdentity
import Stability.Heat

/-! Positivity of integral kernels by positive mixtures of squares.
Only the original form needs an absolute convergence check. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [SFinite μ] {τ : Measure Z} [SFinite τ]

def formValue (μ : Measure X) (K : X × X → ℝ) (u : X → ℂ) :=
  (∫ p, kernelForm K u p ∂μ.prod μ).re

def FormPositive (μ : Measure X) (K : X × X → ℝ) : Prop :=
  ∀ u : X → ℂ, Measurable u → 0 ≤ formValue μ K u

omit [SFinite μ] in
lemma form_mixed {K : X × X → ℝ} {u : X → ℂ}
    (hi : Integrable (kernelForm K u) (μ.prod μ)) :
    Integrable (mixedPair K u u) (μ.prod μ) ∧
    formValue μ K u = ∫ p, mixedPair K u u p ∂μ.prod μ := by
  have he : mixedPair K u u = fun p => (kernelForm K u p).re := by
    funext p
    simp only [mixedPair,kernelForm,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he]
  exact ⟨hi.re,(integral_re hi).symm⟩

omit [SFinite μ] in
lemma form_mul (c : ℝ) (K : X × X → ℝ) (u : X → ℂ) :
    formValue μ (fun p => c*K p) u = c * formValue μ K u := by
  have he : kernelForm (fun p => c*K p) u = fun p => (c:ℂ) * kernelForm K u p := by
    funext p
    rw [kernelForm,kernelForm,Complex.ofReal_mul]
    ring
  rw [formValue,he,integral_const_mul,Complex.re_ofReal_mul,formValue]

omit [SFinite μ] in
lemma positive_mul {c : ℝ} (hc : 0 ≤ c) {K : X × X → ℝ} (hK : FormPositive μ K) :
    FormPositive μ (fun p => c*K p) := by
  intro u hu
  rw [form_mul]
  exact mul_nonneg hc (hK u hu)

lemma form_rank_one (v : X → ℝ) (u : X → ℂ) :
    formValue μ (fun p => v p.1 * v p.2) u = ‖∫ x, (v x:ℂ)*u x ∂μ‖^2 := by
  let f := fun x => (v x:ℂ)*u x
  have he : kernelForm (fun p => v p.1*v p.2) u =
      fun p : X × X => conj (f p.1) * f p.2 := by
    funext p
    simp only [f,kernelForm,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [formValue,he,integral_prod_mul (fun x => conj (f x)) f,integral_conj,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

lemma positive_rank_one (v : X → ℝ) : FormPositive μ (fun p => v p.1 * v p.2) := by
  intro u _
  rw [form_rank_one]
  exact sq_nonneg _

omit [MeasurableSpace X] [SFinite τ] in
lemma kernel_form_row {K : X × X → ℝ} {T : Z → X × X → ℝ}
    {p : X × X}
    (hp : Integrable (fun z => T z p) τ ∧ (∫ z, T z p ∂τ) = K p)
    (hn : ∀ᵐ z ∂τ, 0 ≤ T z p) (u : X → ℂ) :
    Integrable (fun z => kernelForm (T z) u p) τ ∧
    (∫ z, kernelForm (T z) u p ∂τ) = kernelForm K u p ∧
    (∫ z, ‖kernelForm (T z) u p‖ ∂τ) = ‖kernelForm K u p‖ := by
  have hK : 0 ≤ K p := hp.2 ▸ integral_nonneg_of_ae hn
  refine ⟨(hp.1.ofReal.mul_const _).const_mul _,?_,?_⟩
  · unfold kernelForm
    rw [integral_const_mul,integral_mul_const,integral_complex_ofReal,hp.2]
  have he : (fun z => ‖kernelForm (T z) u p‖) =ᵐ[τ]
      fun z => ‖u p.1‖ * (T z p * ‖u p.2‖) := by
    filter_upwards [hn] with z hz
    rw [kernelForm,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hz]
  rw [integral_congr_ae he,integral_const_mul,integral_mul_const,hp.2,
    kernelForm,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hK]

theorem form_mixture {K : X × X → ℝ} {T : Z → X × X → ℝ}
    (hm : Measurable (Function.uncurry T))
    (hr : ∀ᵐ p ∂μ.prod μ, Integrable (fun z => T z p) τ ∧ (∫ z, T z p ∂τ) = K p)
    (hn : ∀ᵐ z ∂τ, ∀ p, 0 ≤ T z p)
    {u : X → ℂ} (hu : Measurable u) (hi : Integrable (kernelForm K u) (μ.prod μ)) :
    formValue μ K u = ∫ z, formValue μ (T z) u ∂τ := by
  let F := fun p z => kernelForm (T z) u p
  have hh := hr.mono (fun p hp => kernel_form_row hp (hn.mono fun z hz => hz p) u)
  have hf : Measurable (Function.uncurry F) := by
    have ht : Measurable (fun p : (X × X) × Z => T p.2 p.1) := hm.comp measurable_swap
    unfold Function.uncurry F kernelForm
    fun_prop
  have hg : Integrable (Function.uncurry F) ((μ.prod μ).prod τ) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    exact ⟨hh.mono fun _ h => h.1,hi.norm.congr (hh.mono fun _ h => h.2.2.symm)⟩
  have he : kernelForm K u =ᵐ[μ.prod μ] fun p => ∫ z, F p z ∂τ :=
    hh.mono fun _ h => h.2.1.symm
  rw [formValue,integral_congr_ae he,integral_integral_swap hg]
  exact (integral_re hg.integral_prod_right).symm

theorem positive_mixture {K : X × X → ℝ} {T : Z → X × X → ℝ}
    (hm : Measurable (Function.uncurry T))
    (hr : ∀ᵐ p ∂μ.prod μ, Integrable (fun z => T z p) τ ∧ (∫ z, T z p ∂τ) = K p)
    (hn : ∀ᵐ z ∂τ, ∀ p, 0 ≤ T z p)
    (ht : ∀ᵐ z ∂τ, FormPositive μ (T z)) : FormPositive μ K := by
  intro u hu
  by_cases hi : Integrable (kernelForm K u) (μ.prod μ)
  · rw [form_mixture hm hr hn hu hi]
    exact integral_nonneg_of_ae (ht.mono fun z hz => hz u hu)
  simp [formValue,integral_undef hi]

end
end Stability
