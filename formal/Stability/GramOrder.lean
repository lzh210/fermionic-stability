import Stability.Gram
import Stability.DoubleExchange

/-! Order in an additive spectral parameter. These lemmas use a.e.
positivity of the denominator so that the homogeneous case is included. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 570000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

structure HeatPositive (μ : Measure X) [SFinite μ] (A : X × X → ℝ) : Prop where
  meas : Measurable A
  pos : ∀ᵐ p ∂μ.prod μ, 0 < A p
  heatpos : ∀ t : ℝ, 0 < t → FormPositive μ (fun p => heat (A p) t)

lemma heat_positive_inv {A : X × X → ℝ} (h : HeatPositive μ A) :
    FormPositive μ (fun p => 1/A p) := by
  have hm := h.meas
  apply positive_mixture (τ:=timeMeasure) (T:=fun t p => heat (A p) t)
  · unfold Function.uncurry heat; fun_prop
  · exact h.pos.mono (fun _ hp => heat_laplace hp)
  · exact Eventually.of_forall (fun _ _ => (exp_pos _).le)
  exact time_positive.mono h.heatpos

lemma heat_positive_shift {A : X × X → ℝ} (h : HeatPositive μ A) {s : ℝ}
    (hs : 0 ≤ s) : HeatPositive μ (fun p => A p+s) := by
  refine ⟨h.meas.add_const _,h.pos.mono (fun _ hp => add_pos_of_pos_of_nonneg hp hs),?_⟩
  intro t ht
  have he : (fun p => heat (A p+s) t) = fun p => heat s t * heat (A p) t := by
    funext p
    unfold heat
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact positive_mul (exp_pos _).le (h.heatpos _ ht)

lemma heat_positive_diff {A : X × X → ℝ} (h : HeatPositive μ A) {s : ℝ}
    (hs : 0 ≤ s) : FormPositive μ (fun p => 1/A p - 1/(A p+s)) := by
  have hm := h.meas
  let T := fun t p => heat (A p) t - heat (A p+s) t
  have he (t : ℝ) : T t = fun p => (1-heat s t) * heat (A p) t := by
    funext p
    dsimp only [T,heat]
    rw [sub_mul,one_mul,← exp_add]
    congr 2
    ring
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ 1-heat s t :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hs) ht.le))
  apply positive_mixture (τ:=timeMeasure) (T:=T)
  · unfold Function.uncurry T heat; fun_prop
  · filter_upwards [h.pos] with p hp
    obtain ⟨hi,hv⟩ := heat_laplace hp
    obtain ⟨hj,hw⟩ := heat_laplace (add_pos_of_pos_of_nonneg hp hs)
    exact ⟨hi.sub hj,(integral_sub hi hj).trans (by rw [hv,hw])⟩
  · filter_upwards [time_positive] with t ht
    rw [he]
    exact fun _ => mul_nonneg (hn t ht) (exp_pos _).le
  filter_upwards [time_positive] with t ht
  rw [he]
  exact positive_mul (hn t ht) (h.heatpos t ht)

omit [SFinite μ] in
lemma form_sub {K L : X × X → ℝ} {u : X → ℂ} (hi : Integrable (kernelForm K u) (μ.prod μ))
    (hj : Integrable (kernelForm L u) (μ.prod μ)) :
    formValue μ (fun p => K p-L p) u = formValue μ K u - formValue μ L u := by
  have he : kernelForm (fun p => K p-L p) u = fun p => kernelForm K u p - kernelForm L u p := by
    funext p
    rw [kernelForm,kernelForm,kernelForm,Complex.ofReal_sub,sub_mul,mul_sub]
  rw [formValue,he,integral_sub hi hj,Complex.sub_re]
  rfl

def pairDenom (ω : ℝ) (p : Momentum × Momentum) :=
  ‖p.1‖^2+‖p.2‖^2+2*ω^2

lemma pair_heat_positive (ω : ℝ) : HeatPositive volume (pairDenom ω) := by
  refine ⟨?_,?_,?_⟩
  · unfold pairDenom; fun_prop
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero] with p hp
    unfold pairDenom
    positivity
  intro t _
  let v := fun x : Momentum => heat (‖x‖^2+ω^2) t
  have he : (fun p => heat (pairDenom ω p) t) = fun p => v p.1*v p.2 := by
    funext p
    dsimp only [pairDenom,heat,v]
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact positive_rank_one _

lemma pair_gram (ω : ℝ) : FormPositive volume (pairKernel ω) := by
  have he : pairKernel ω = fun p => 1/(2*π^2)*(1/pairDenom ω p) := by
    funext p
    simp only [pairKernel,pairDenom,one_div,mul_inv_rev]
    ring
  rw [he]
  exact positive_mul (by positivity) (heat_positive_inv (pair_heat_positive _))

theorem pair_gram_order (ω : ℝ) {s : ℝ} (hs : 0 ≤ s) : FormPositive volume
    (fun p => pairKernel ω p - 1/(2*π^2*(pairDenom ω p+s))) := by
  have h := positive_mul (show 0 ≤ 1/(2*π^2) by positivity)
    (heat_positive_diff (pair_heat_positive ω) hs)
  convert h using 1
  funext p
  simp only [pairKernel,pairDenom,one_div,mul_inv_rev]
  ring

end
end Stability
