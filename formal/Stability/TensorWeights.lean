import Stability.TensorSpec
import Stability.FourierForms

/-! Bessel potential coordinates for weighted Hilbert spaces, with their inverses and exact norms. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {D : Type} [MeasureSpace D]
variable {U : L D ≃ₗᵢ[ℂ] L D} {w : D → ℝ} {A : L D → Prop}
    {f g x y : L D}


lemma bessel_single (hx : bessel U w f x) (hy : bessel U w f y) : x=y := by
  apply Lp.ext
  filter_upwards [hx,hy] with p hp hq
  exact hp.trans hq.symm

lemma bessel_injective (h : ∀ p, 1 ≤ w p) (hx : bessel U w f x) (hy : bessel U w g x) :
    f=g := by
  apply U.injective
  apply Lp.ext
  filter_upwards [hx,hy] with p hp hq
  have hw : 0 < w p := lt_of_lt_of_le one_pos (h p)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne') (hp.symm.trans hq)

lemma bessel_linear (hx : bessel U w f x) (hy : bessel U w g y) (c : ℂ) :
    bessel U w (c • f + g) (c • x+y) := by
  unfold bessel
  rw [map_add,map_smul]
  filter_upwards [hx,hy,Lp.coeFn_add (c • x) y,Lp.coeFn_smul c x,
    Lp.coeFn_add (c • U f) (U g),Lp.coeFn_smul c (U f)] with p hp hq h₁ h₂ h₃ h₄
  simp only [h₁,h₃,Pi.add_apply,h₂,h₄,Pi.smul_apply,smul_eq_mul,hp,hq]
  ring

lemma bessel_sq (hw : 0 ≤ w) (U : L D ≃ₗᵢ[ℂ] L D) (f : L D) (p : D) :
    ‖(√(w p) : ℂ) * U f p‖^2 = w p * ‖U f p‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw p)]

lemma bessel_integrable (hw : 0 ≤ w) (hx : bessel U w f x) :
    Integrable (fun p => w p * ‖U f p‖^2) ∧ ‖x‖^2 = ∫ p, w p * ‖U f p‖^2 := by
  have he : (fun p => ‖x p‖^2) =ᵐ[volume] (fun p => w p * ‖U f p‖^2) := by
    filter_upwards [hx] with p hp
    rw [hp,bessel_sq hw]
  have hn : ‖x‖^2 = ∫ p, ‖x p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hn,integral_congr_ae he]
  exact ⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)).congr he,rfl⟩

lemma bessel_onto (U : L D ≃ₗᵢ[ℂ] L D) (hw : Measurable w) (h : ∀ p, 1 ≤ w p) (x : L D) :
    ∃! f, bessel U w f x := by
  let g := fun p => x p / (√(w p) : ℂ)
  have hm : Measurable g := by
    have hx := (Lp.stronglyMeasurable x).measurable
    unfold g
    fun_prop
  have hv : MemLp g 2 volume := by
    apply (Lp.memLp x).mono hm.aestronglyMeasurable
    filter_upwards with p
    unfold g
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (h p))
  let f := U.symm (hv.toLp _)
  have hf : bessel U w f x := by
    unfold bessel f
    rw [U.apply_symm_apply]
    filter_upwards [hv.coeFn_toLp] with p hp
    have hw' := lt_of_lt_of_le one_pos (h p)
    rw [hp]
    exact (mul_div_cancel₀ (x p) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw').ne')).symm
  exact ⟨f,hf,fun _ hg => bessel_injective h hg hf⟩

lemma bessel_domain (U : L D ≃ₗᵢ[ℂ] L D) (hw : Measurable w) (h : 0 ≤ w) (f : L D) :
    Integrable (fun p => w p * ‖U f p‖^2) ↔ ∃! x, bessel U w f x := by
  constructor
  · intro hi
    let g := fun p => (√(w p) : ℂ) * U f p
    have hm : Measurable g := by
      have hx := (Lp.stronglyMeasurable (U f)).measurable
      unfold g
      fun_prop
    have hv : MemLp g 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
      simpa only [g,bessel_sq h] using hi
    exact ⟨hv.toLp _,hv.coeFn_toLp,fun _ hy => bessel_single hy hv.coeFn_toLp⟩
  rintro ⟨x,hx,_⟩
  exact (bessel_integrable h hx).1

lemma bessel_coordinates (hw : Measurable w) (h : ∀ p, 1 ≤ w p)
    (ha : ∀ f x, bessel U w f x → (A f ↔ A x))
    (S : Submodule ℂ (L D)) (hs : IsClosed (S : Set (L D))) (he : ∀ x, x ∈ S ↔ A x) :
    coordinates U w A := by
  have h0 : 0 ≤ w := fun p => zero_le_one.trans (h p)
  exact ⟨bessel_domain U hw h0,bessel_onto U hw h,fun f x hx =>
    ⟨ha f x hx,(bessel_integrable h0 hx).2⟩,fun _ _ _ _ => bessel_linear,⟨S,hs,he⟩⟩

lemma bessel_anti (h : ∀ p, 1 ≤ w p) (hx : bessel U w f x)
    (σ : D → D) (hs : MeasurePreserving σ) (hw : ∀ p, w (σ p)=w p) :
    (∀ᵐ p, U f (σ p) = -U f p) ↔ ∀ᵐ p, x (σ p) = -x p := by
  constructor
  · intro ha
    filter_upwards [hx,hs.quasiMeasurePreserving.ae hx,ha] with p hp hq ht
    rw [hq,hw,ht,hp,mul_neg]
  intro ha
  filter_upwards [hx,hs.quasiMeasurePreserving.ae hx,ha] with p hp hq ht
  rw [hq,hw,hp,← mul_neg] at ht
  have hw' := lt_of_lt_of_le one_pos (h p)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw').ne') ht

end
end Stability

