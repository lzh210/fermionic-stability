import Stability.ActionPrice

/-! Integration of the two Young inequalities for the heavy exchange
and the one for the light exchange. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def gapDensity (b : ℝ) (v : Charge) (p : Pair3) := heavyGap b p * ‖v p‖^2

variable {r b d C : ℝ} {v f : Pair3 → ℂ}

lemma gap_integral (hb : 0 < b) (ha : b < 1) (hv : BaseCharge b v) :
    Integrable (gapDensity b v) ∧
    (∫ p, gapDensity b v p) =
      cost6 (homD b) v - cost6 (heavyPrice b) v - 3/40 * (∫ p, spectatorDensity b v p) := by
  have hi := (heavy_price_estimate hb ha hv).1
  have hj := debit_integrable hb ha hv
  have he : gapDensity b v =
      ((diagonalDensity b v - fun p => heavyPrice b p * ‖v p‖^2) -
       (fun p => 3/40*(lightDebit b p * ‖v p‖^2))) := by
    funext p
    simp only [gapDensity,heavyGap,diagonalDensity,homD,Pi.sub_apply,sub_mul,mul_assoc]
  rw [he]
  refine ⟨(hv.finite.sub hi).sub (hj.const_mul _),?_⟩
  rw [integral_sub' (hv.finite.sub hi) (hj.const_mul _),integral_sub' hv.finite hi,integral_const_mul]
  rfl

lemma density_flip {w : Pair3 → ℝ} (hi : Integrable w) :
    Integrable (w ∘ Prod.swap) ∧ (∫ p, (w ∘ Prod.swap) p) = ∫ p, w p := by
  rw [Measure.volume_eq_prod] at hi ⊢
  exact ⟨hi.swap,integral_prod_swap w⟩

lemma penalty_estimate (hb : 0 < b) (ha : b < 1) (hf : BaseCharge b f) :
    Integrable (penaltyDensity b f) ∧ (∫ p, penaltyDensity b f p) ≤ variance6 b f :=
  response_penalty hb ha hf

theorem light_action_upper (hb : 0 < b) (ha : b < 1) (hf : BaseCharge b f)
    (hd : 0 < d) (est : ActionEstimate b d 0 C) :
    oddInternal b (response b f) ≤ (d+C) * variance6 b f := by
  obtain ⟨hi,hi'⟩ := penalty_estimate hb ha hf
  obtain ⟨hj,hj'⟩ := est f hf
  have hu := response_base hb ha hf
  refine (odd_self_upper hb ha hu ((hi.const_mul d).add hj) ?_).trans ?_
  · filter_upwards [omega_internal_bounds hb ha] with p hp
    simp only [Pi.add_apply,actionDensity,actionPrice,zero_mul,add_zero]
    exact single_self_point hd hp _ _
  rw [integral_add' (hi.const_mul _) hj,integral_const_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hi' hd.le) hj'

lemma swapped_increment (hb : 0 < b) (ha : b < 1) (hf : BaseCharge b f) (hv : BaseCharge b v)
    {w : Pair3 → ℝ} (hi : Integrable w)
    (h : ∀ᵐ p, ⟪f p, channelAction (1-b) (f ∘ Prod.swap) p.swap⟫ +
      2*⟪v p,channelAction (1-b) (f ∘ Prod.swap) p.swap⟫ ≤ w p) :
    oddInternal (1-b) ((f+v) ∘ Prod.swap) - oddInternal (1-b) (v ∘ Prod.swap) ≤ ∫ p, w p := by
  obtain ⟨hj,hv'⟩ := density_flip hi
  apply le_trans _ hv'.le
  refine odd_increment_upper (sub_pos.mpr ha) (sub_lt_self _ hb) (base_flip hf) (base_flip hv) hj ?_
  rw [Measure.volume_eq_prod] at h ⊢
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h

lemma heavy_action_point (hr : 0 < r) (he : row r = 1) (hd : 0 < d)
    (f v : Charge) (hb : b = lightMass r) :
    ∀ᵐ p, ⟪response b f p,channelAction (1-b) (response b f ∘ Prod.swap) p.swap⟫ +
      2*⟪v p,channelAction (1-b) (response b f ∘ Prod.swap) p.swap⟫ ≤
    d * penaltyDensity b f p + actionDensity (1-b) d 1 (f ∘ Prod.swap) p.swap +
      gapDensity b v p := by
  have h := critical_light hr he
  rw [← hb] at h
  have hi := critical_inverse hr he
  rw [← hb] at hi
  filter_upwards [hi,omega_internal_bounds h.1 (light_parameters h).1] with p hi hp
  let z := channelAction (1-b) (response b f ∘ Prod.swap) p.swap
  have h₁ := single_self_point hd hp (response b f p) z
  have h₂ := complex_double_young hi.1 hi.2 (v p) z
  rw [density_swap,penaltyDensity,gapDensity]
  dsimp only [z] at h₁ h₂
  linarith only [h₁,h₂]

end
end Stability
