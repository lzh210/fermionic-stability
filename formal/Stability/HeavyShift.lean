import Stability.HeavyWeight

/-! Signed estimate on arbitrary complex charges for the adverse
heavy exchange, with the spectator present. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def bareD (a : ℝ) (x : Momentum) := √(1-a^2)*‖x‖
def heavyShiftPrice (a m s : ℝ) (x : Momentum) :=
  signedPrice s (bareD a x) (singleD a m x)
def cappedPrice (a m s : ℝ) (x : Momentum) :=
  min (2*bareD a x) (heavyShiftPrice a m s x)

variable {a m s : ℝ} {u : Vector3}

lemma bare_to_single_D (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (x : Momentum) :
    bareD a x ≤ singleD a m x := by
  have hp : 0 < 1-a^2 := by nlinarith
  rw [singleD,bareD,Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp.le]
  linarith

lemma odd_cost_bound {r : Momentum → ℝ} (hr : RadialCost r) (hn : ∀ᵐ x, 0 ≤ r x)
    (hu : SingleDomain u) : singleCost r (oddPart inversion3 u) ≤ singleCost r u := by
  rw [single_cost_split hr hu inversion3]
  exact le_add_of_nonneg_left (integral_nonneg_of_ae
    (hn.mono fun _ h => mul_nonneg h (sq_nonneg _)))

lemma odd_shift_bound (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m)
    (hu : SingleDomain u) : oddValue a m u ≤ singleCost (singlePrice a m) u := by
  rw [odd_value_identity ha hb hm hu]
  exact (odd_price_bound ha hb hm (odd_domain hu _) (odd_reversed inversion_involutive u)).trans
    (odd_cost_bound (single_price_radial ha hb hm)
      (Eventually.of_forall fun _ => (single_price_range ha hb hm _).1) hu)

lemma heavy_price_measurable (a m s : ℝ) : Measurable (heavyShiftPrice a m s) :=
  signed_price_measurable s (by unfold bareD; fun_prop) (by unfold singleD; fun_prop)

lemma capped_nonneg (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hs : 0 < s) :
    ∀ᵐ x, 0 ≤ cappedPrice a m s x := by
  have hp : 0 < 1-a^2 := by nlinarith
  filter_upwards [momentum_ne_zero] with x hx
  have hA : 0 < bareD a x := by unfold bareD; positivity
  exact le_min (by positivity) (signed_price_range hs hA (bare_to_single_D ha hb hm x)).1

lemma capped_radial (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hs : 0 < s) :
    RadialCost (cappedPrice a m s) := by
  constructor
  · intro R x
    simp only [cappedPrice,heavyShiftPrice,bareD,singleD,R.norm_map]
  intro v hv
  have h : Measurable (cappedPrice a m s) := by
    clear hv v
    exact Measurable.min (by unfold bareD; fun_prop) (heavy_price_measurable _ _ _)
  apply (hv.2.const_mul (2*√(1-a^2))).mono' (h.mul (hv.1.norm.pow_const _)).aestronglyMeasurable
  filter_upwards [capped_nonneg ha hb hm hs] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx (sq_nonneg _)),← mul_assoc,mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)

lemma heavy_capped_row (ha : 0 < a) (hb : a < 1) (he : angularNorm a = 1)
    (hm : 0 ≤ m) (hs : 0 < s) :
    ∀ᵐ x, dirRow a 0 (spectralWeight (s/√(1-a^2))) x ≤ cappedPrice a m s x := by
  filter_upwards [momentum_ne_zero] with x hx
  have hp : 0 < 1-a^2 := by nlinarith
  have hA : 0 < bareD a x := by unfold bareD; positivity
  rw [heavy_law_row ha hb hx hs]
  have law := heavy_reciprocal_law ha hb he (norm_direction hx)
  exact le_min ((signed_law_bound law hs hA le_rfl).trans
    (signed_price_range hs hA le_rfl).2) (signed_law_bound law hs hA (bare_to_single_D ha hb hm x))

theorem heavy_signed_bound (ha : 0 < a) (hb : a < 1) (he : angularNorm a = 1)
    (hm : 0 ≤ m) (hs : 0 < s) (hu : SingleDomain u)
    (hi : Integrable (fun x => singleD a m x*‖u x‖^2)) :
    Integrable (fun x => heavyShiftPrice a m s x*‖u x‖^2) ∧
      oddValue a m u ≤ singleCost (heavyShiftPrice a m s) u := by
  have hp : 0 < 1-a^2 := by nlinarith
  have hj := signed_price_integrable hs (a:=bareD a) (d:=singleD a m)
    (by unfold bareD; fun_prop) (by unfold singleD; fun_prop)
    (momentum_ne_zero.mono fun x hx => ⟨by unfold bareD; positivity,bare_to_single_D ha hb hm x⟩)
    hu.1 hi
  have hr := capped_radial ha hb hm hs
  have h₁ := (odd_value_order ha hb le_rfl hu hm).2.1
  rw [zero_add,odd_value_identity ha hb le_rfl hu] at h₁
  have h₂ := odd_single_schur ha hb le_rfl (spectral_row_weight (by positivity : 0 ≤ s/√(1-a^2)))
    hr (heavy_capped_row ha hb he hm hs) (odd_domain hu inversion3) (odd_reversed inversion_involutive u)
  have h₃ := odd_cost_bound hr (capped_nonneg ha hb hm hs) hu
  refine ⟨hj,h₁.trans (h₂.trans (h₃.trans ?_))⟩
  exact integral_mono (hr.finite hu) hj (fun _ =>
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

end
end Stability
