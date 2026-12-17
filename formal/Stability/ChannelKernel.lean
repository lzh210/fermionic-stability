import Stability.InternalOverlap

/-! Absolute integrability of the mixed single exchange on almost
every spectator slice. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 670000

def channelAction (c : ℝ) (u : Charge) (p : Pair3) :=
  action (oddExchange c p.1) (atCenter u p.1) p.2

def channelProduct (c : ℝ) (u v : Charge) (k : Momentum) (p : Pair3) :=
  conj (u (k,p.1))*((oddExchange c k p:ℂ)*v (k,p.2))

def complexSize {X : Type*} (u : X → ℂ) (x : X) := (‖u x‖:ℂ)

lemma complex_size_norm {X : Type*} (u : X → ℂ) (x : X) : ‖complexSize u x‖ = ‖u x‖ := by
  rw [complexSize,Complex.norm_real,Real.norm_eq_abs,abs_norm]

variable {c : ℝ} {u v : Pair3 → ℂ}

lemma channel_action_meas (c : ℝ) (hu : Measurable u) : Measurable (channelAction c u) := by
  have hm : Measurable (fun p : Pair3 × Momentum =>
      oddExchange c p.1.1 (p.1.2,p.2) • u (p.1.1,p.2)) := by
    unfold oddExchange reflected lightShift exchangeKernel kinetic; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma base_complex_size (hu : BaseCharge c u) : BaseCharge c (complexSize u) := by
  refine ⟨by have := hu.meas; unfold complexSize; fun_prop,?_⟩
  apply hu.finite.congr
  exact Eventually.of_forall fun x => by rw [diagonalDensity,diagonalDensity,complex_size_norm]

lemma channel_diagonal (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) :
    ∀ᵐ k, Integrable (channelProduct c u u k) := by
  filter_upwards [spectator_good hc hc' hu] with k hk
  have hi := odd_absolute hc hc' (light_offset_nonneg hc k) hk.2.1
  rw [← Measure.volume_eq_prod] at hi
  apply ((preserving_line_translation c k).integrable_comp_of_integrable hi).congr
  exact Eventually.of_forall fun q => (translated_odd_density hc u k q).symm

lemma complex_size_add {X : Type*} (u v : X → ℂ) (x : X) :
    ‖(complexSize u+complexSize v) x‖ = ‖u x‖+‖v x‖ := by
  rw [Pi.add_apply,complexSize,complexSize,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

lemma channel_product_finite (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u)
    (hv : BaseCharge c v) : ∀ᵐ k, Integrable (channelProduct c u v k) := by
  have hi := channel_diagonal hc hc' (base_add (base_complex_size hu) (base_complex_size hv))
  filter_upwards [hi] with k hk
  apply hk.mono
  · have := hu.meas
    have := hv.meas
    have := odd_kernel_measurable c k
    apply Measurable.aestronglyMeasurable
    unfold channelProduct
    fun_prop
  filter_upwards with p
  simp only [channelProduct,norm_mul,Complex.norm_conj,complex_size_add]
  exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
    (by positivity) (by positivity)

lemma channel_symmetric (hc : 0 < c) (k p x : Momentum) :
    oddExchange c k (p,x) = oddExchange c k (x,p) := by
  rw [← translated_odd hc,← translated_odd hc]
  simp only [oddSingle,reflectedKernel,inversion_apply,single_negative c _ (p+lightShift c k),
    single_kernel_symm c _ (x+lightShift c k)]

lemma channel_flip (hc : 0 < c) (u v : Charge) (k : Momentum) :
    (∫ p, channelProduct c u v k p).re = (∫ p, channelProduct c v u k p).re := by
  rw [Measure.volume_eq_prod,← integral_prod_swap (channelProduct c u v k)]
  have he : (fun p => channelProduct c u v k p.swap) =
      fun p => conj (channelProduct c v u k p) := by
    funext p
    simp only [channelProduct,Prod.swap,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    rw [channel_symmetric hc k p.2 p.1]
    ring
  rw [he,integral_conj,Complex.conj_re]

end
end Stability
