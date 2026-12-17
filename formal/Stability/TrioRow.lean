import Stability.HeavyShift
import Stability.Boundary
import Stability.BestSingle

/-! The paired radial row is increasing in the mass fraction, even with
a radial profile in Schur's inequality. The comparison is at the same
dimensionless argument. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 620000

variable {a c α s A : ℝ} {n z : Momentum} {u : Vector3}

lemma critical_angular_fraction (h : CriticalRatio α) :
    0 < α/(1+α) ∧ α/(1+α) < 1 ∧ angularNorm (α/(1+α)) = 1 := by
  have hp := h.1
  have h₁ : 0 < α/(1+α) := by positivity
  have h₂ : α/(1+α) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨h₁,h₂,by rw [norm_eq_row h₁ h₂,← lambda_closed h₁ h₂,h.2]⟩

lemma ratio_to_fraction (h : CriticalRatio α) (hb : a < 1) :
    a/(1-a) ≤ α ↔ a ≤ α/(1+α) := by
  have hp := h.1
  rw [div_le_iff₀ (sub_pos.mpr hb),le_div_iff₀ (by positivity)]
  constructor <;> intro h₀ <;> linarith only [h₀]

theorem heavy_probability_mono (ha : 0 < a) (hac : a ≤ c) (hc : c < 1)
    (hn : ‖n‖ = 1) (hz : z ≠ 0) :
    heavyProb a n z ≤ heavyProb c n z := by
  have hb := hac.trans_lt hc
  have hp := ha.trans_le hac
  have hq : 0 < 1-c^2 := by nlinarith
  have ht := pow_le_pow_left₀ ha.le hac 2
  have hs : tangent a ≤ tangent c := by
    exact (div_le_div_of_nonneg_right hac (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hp.le (Real.sqrt_pos.mpr hq)
        (Real.sqrt_le_sqrt (sub_le_sub_left ht 1)))
  have hd : 0 < heavyProduct c n z :=
    mul_pos (row_denom_pos hp hc hn _) (row_denom_pos hp hc hn _)
  have hm : heavyProduct c n z ≤ heavyProduct a n z := by
    simp only [heavy_product_expansion]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ⟪n,z⟫)]
  have hD := hd.trans_le hm
  rw [heavy_density_fraction ha hb hn hz,heavy_density_fraction hp hc hn hz]
  exact mul_le_mul (div_le_div_of_nonneg_right hs (sq_nonneg _))
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hm (by positivity))) (by positivity)
    (by unfold tangent; positivity)

lemma heavy_law_comparison (ha : 0 < a) (hac : a ≤ c) (hc : c < 1)
    (hn : ‖n‖ = 1) (hs : 0 < s) (hA : 0 < A) :
    lawRow (heavyProb a n) s A ≤ lawRow (heavyProb c n) s A := by
  have hi {b : ℝ} (h : 0 < b) (h' : b < 1) :
      Integrable (fun z => heavyProb b n z * weight (s/A/‖z‖)) := by
    apply probability_factor (heavy_prob_integral h h' hn).1 (heavy_prob_nonneg h h' hn)
      (w:=fun z => weight (s/A/‖z‖)) (by unfold weight; fun_prop)
    intro z
    refine ⟨(weight_pos (by positivity)).le,?_⟩
    exact (weight_antitone le_rfl (by positivity : 0 ≤ s/A/‖z‖)).trans (by norm_num [weight])
  apply div_le_div_of_nonneg_right _ (weight_pos (by positivity)).le
  apply mul_le_mul_of_nonneg_left _ hA.le
  exact integral_mono_ae (hi ha (hac.trans_lt hc)) (hi (ha.trans_le hac) hc)
    (momentum_ne_zero.mono fun z hz => mul_le_mul_of_nonneg_right
      (heavy_probability_mono ha hac hc hn hz) (weight_pos (by positivity)).le)

def trioPrice (a s : ℝ) (x : Momentum) := signedPrice s (bareD a x) (bareD a x)

lemma trio_price_range (ha : 0 < a) (hb : a < 1) (hs : 0 < s) :
    ∀ᵐ x, 0 ≤ trioPrice a s x ∧ trioPrice a s x ≤ 2*bareD a x := by
  have hp : 0 < 1-a^2 := by nlinarith
  filter_upwards [momentum_ne_zero] with x hx
  exact signed_price_range hs (by unfold bareD; positivity) le_rfl

lemma trio_price_radial (ha : 0 < a) (hb : a < 1) (hs : 0 < s) :
    RadialCost (trioPrice a s) := by
  constructor
  · intro R x
    simp only [trioPrice,bareD,R.norm_map]
  intro v hv
  have h : Measurable (bareD a) := by unfold bareD; fun_prop
  exact signed_price_integrable hs h h (momentum_ne_zero.mono fun _ hx =>
    ⟨by have : 0 < 1-a^2 := by nlinarith
        unfold bareD
        positivity,le_rfl⟩) hv.1 ((bare_cost_radial a).finite hv)

lemma trio_row_bound (h : CriticalRatio α) (ha : 0 < a) (hb : a < 1)
    (hr : a/(1-a) ≤ α) (hs : 0 < s) :
    ∀ᵐ x, dirRow a 0 (spectralWeight (s/√(1-a^2))) x ≤ trioPrice a s x := by
  filter_upwards [momentum_ne_zero] with x hx
  obtain ⟨hc,hc',he⟩ := critical_angular_fraction h
  have hp : 0 < 1-a^2 := by nlinarith
  have hA : 0 < bareD a x := by unfold bareD; positivity
  have hn := norm_direction hx
  rw [heavy_law_row ha hb hx hs]
  exact (heavy_law_comparison ha ((ratio_to_fraction h hb).mp hr) hc' hn hs hA).trans
    (signed_law_bound (heavy_reciprocal_law hc hc' he hn) hs hA le_rfl)

theorem trio_schur (h : CriticalRatio α) (ha : 0 < a) (hb : a < 1) (hr : a/(1-a) ≤ α)
    (hs : 0 < s) (hu : SingleDomain u) {m : ℝ} (hm : 0 ≤ m) :
    -physicalValue a m u ≤ singleCost (trioPrice a s) u := by
  have hp : 0 < 1-a^2 := by nlinarith
  have hj := trio_price_radial ha hb hs
  obtain ⟨_,h₁,h₂⟩ := odd_value_order ha hb le_rfl hu hm
  rw [zero_add,odd_value_identity ha hb le_rfl hu] at h₁
  rw [zero_add] at h₂
  have h₃ := odd_single_schur ha hb le_rfl (spectral_row_weight (by positivity : 0 ≤ s/√(1-a^2)))
    hj (trio_row_bound h ha hb hr hs) (odd_domain hu inversion3) (odd_reversed inversion_involutive u)
  exact (show -physicalValue a m u ≤ oddValue a m u by linarith only [h₂]).trans (h₁.trans (h₃.trans
    (odd_cost_bound hj ((trio_price_range ha hb hs).mono fun _ hx => hx.1) hu)))

end
end Stability

