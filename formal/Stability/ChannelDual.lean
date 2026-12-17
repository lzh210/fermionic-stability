import Stability.ChannelKernel

/-! Duality between the single exchange and its integral kernel action. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 620000

def channelPairing (c : ℝ) (u v : Charge) (p : Pair3) := ⟪u p,channelAction c v p⟫

variable {c : ℝ} {u v : Pair3 → ℂ}

lemma channel_duality (k : Momentum) (hi : Integrable (channelProduct c u v k)) :
    Integrable (fun x => channelPairing c u v (k,x)) ∧
    (∫ p, channelProduct c u v k p).re = ∫ x, channelPairing c u v (k,x) := by
  rw [Measure.volume_eq_prod] at hi ⊢
  have he (x : Momentum) : (∫ y, channelProduct c u v k (x,y)).re =
      channelPairing c u v (k,x) := by
    simp only [channelProduct,integral_mul_const,channelPairing,complex_inner_re,
      channelAction,atCenter,action,Complex.real_smul,mul_comm (conj _)]
  have hm : Integrable (fun x => (∫ y, channelProduct c u v k (x,y)).re) := hi.integral_prod_left.re
  have hv : (∫ p, channelProduct c u v k p ∂volume.prod volume).re =
      ∫ x, (∫ y, channelProduct c u v k (x,y)).re := by
    rw [integral_prod _ hi]
    exact (integral_re hi.integral_prod_left).symm
  simp_rw [he] at hm hv
  exact ⟨hm,hv⟩

lemma channel_expand (c : ℝ) (u v : Charge) (k : Momentum) :
    channelProduct c (u+v) (u+v) k =
      (channelProduct c u u k+channelProduct c v v k)+
      (channelProduct c u v k+channelProduct c v u k) := by
  funext p
  simp only [channelProduct,Pi.add_apply,map_add]
  ring

lemma odd_line_product (hc : 0 < c) (u : Charge) (k : Momentum) :
    oddLine c u k = (∫ p, channelProduct c u u k p).re :=
  odd_line_eq hc u k

lemma channel_increment (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) (hv : BaseCharge c v) :
    ∀ᵐ k, Integrable (fun x => channelPairing c u u (k,x)) ∧
      Integrable (fun x => channelPairing c v u (k,x)) ∧
      oddLine c (u+v) k - oddLine c v k =
        ∫ x, channelPairing c u u (k,x) + 2*channelPairing c v u (k,x) := by
  filter_upwards [channel_diagonal hc hc' hu,channel_diagonal hc hc' hv,
    channel_product_finite hc hc' hu hv,channel_product_finite hc hc' hv hu] with k h₁ h₂ h₃ h₄
  obtain ⟨hi,hi'⟩ := channel_duality k h₁
  obtain ⟨hj,hj'⟩ := channel_duality k h₄
  refine ⟨hi,hj,?_⟩
  rw [odd_line_product hc,odd_line_product hc,channel_expand,
    integral_add' (h₁.add h₂) (h₃.add h₄),integral_add' h₁ h₂,integral_add' h₃ h₄,
    integral_add hi (hj.const_mul 2),integral_const_mul]
  simp only [Complex.add_re,channel_flip hc u v k,hi',hj']
  ring

theorem odd_increment_upper (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) (hv : BaseCharge c v)
    {w : Pair3 → ℝ} (hi : Integrable w)
    (h : ∀ᵐ p, channelPairing c u u p + 2*channelPairing c v u p ≤ w p) :
    oddInternal c (u+v)-oddInternal c v ≤ ∫ p, w p := by
  have h₁ := (odd_internal_bound hc hc' (base_add hu hv)).1
  have h₂ := (odd_internal_bound hc hc' hv).1
  obtain ⟨hj,hv'⟩ := norm_fiber hi
  rw [Measure.volume_eq_prod] at hi h
  rw [oddInternal,oddInternal,← integral_sub h₁ h₂,← hv']
  apply integral_mono_ae (h₁.sub h₂) hj
  filter_upwards [channel_increment hc hc' hu hv,hi.prod_right_ae,Measure.ae_ae_of_ae_prod h]
    with k hk hm hl
  rw [Pi.sub_apply,hk.2.2]
  exact integral_mono_ae (hk.1.add (hk.2.1.const_mul 2)) hm hl

theorem odd_self_upper (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u)
    {w : Pair3 → ℝ} (hi : Integrable w)
    (h : ∀ᵐ p, channelPairing c u u p ≤ w p) : oddInternal c u ≤ ∫ p, w p := by
  obtain ⟨hj,hv'⟩ := norm_fiber hi
  rw [Measure.volume_eq_prod] at hi h
  rw [← hv']
  apply integral_mono_ae (odd_internal_bound hc hc' hu).1 hj
  filter_upwards [channel_diagonal hc hc' hu,hi.prod_right_ae,Measure.ae_ae_of_ae_prod h] with k hk hm hl
  rw [odd_line_product hc,(channel_duality k hk).2]
  exact integral_mono_ae (channel_duality k hk).1 hm hl

end
end Stability
