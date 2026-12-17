import Stability.Translated
import Stability.BestSingle

/-! Single-exchange reduction for the internal form in six dimensions. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

variable {a σ : ℝ} {u : Pair3 → ℂ}

lemma spectator_cost_integrable (ha : 0 < a) (hb : a < 1) (hu : BaseCharge a u) :
    Integrable (fun q => spectatorEnergy a q * ‖u q‖^2) := by
  apply dominated_density hu
  · unfold spectatorEnergy bareD lightShift; fun_prop
  filter_upwards with q
  rw [abs_of_nonneg (by unfold spectatorEnergy bareD; positivity : 0 ≤ spectatorEnergy a q)]
  exact shifted_bare ha hb q

lemma odd_line_bound (ha : 0 < a) (hb : a < 1) (hu : BaseCharge a u) :
    ∀ᵐ k, |oddLine a u k| ≤ angularNorm a * ∫ p, spectatorEnergy a (k,p)*‖u (k,p)‖^2 := by
  filter_upwards [spectator_good ha hb hu,odd_line_nonneg ha hb hu] with k hk hn
  have hf := hk.2.1
  rw [abs_of_nonneg hn,oddLine,odd_value_identity ha hb (light_offset_nonneg ha k) hf]
  have h := odd_scale_bound ha hb (light_offset_nonneg ha k) (odd_domain hf inversion3)
    (odd_reversed inversion_involutive _)
  have h₁ := odd_cost_bound (bare_cost_radial a)
    (Eventually.of_forall fun x => by positivity) hf
  apply (h.trans (mul_le_mul_of_nonneg_left h₁ (angular_norm_positive ha hb).le)).trans_eq
  rw [singleCost,← integral_add_right_eq_self
    (fun x => √(1-a^2)*‖x‖ * ‖spectatorLine a u k x‖^2) (lightShift a k)]
  simp only [spectatorEnergy,bareD,spectatorLine,add_sub_cancel_right]

theorem odd_internal_bound (ha : 0 < a) (hb : a < 1) (hu : BaseCharge a u) :
    Integrable (oddLine a u) ∧ 0 ≤ oddInternal a u ∧
      oddInternal a u ≤ angularNorm a * cost6 (spectatorEnergy a) u := by
  obtain ⟨hi,hv⟩ := norm_fiber (spectator_cost_integrable ha hb hu)
  have h := odd_line_bound ha hb hu
  have hj := (hi.const_mul _).mono' (odd_line_measurable a hu.meas).aestronglyMeasurable h
  refine ⟨hj,integral_nonneg_of_ae (odd_line_nonneg ha hb hu),?_⟩
  have hh := integral_mono_ae hj (hi.const_mul _) (h.mono fun _ hb' => (le_abs_self _).trans hb')
  rw [integral_const_mul,hv] at hh
  exact hh

lemma single_joint_integrable (ha : 0 < a) (hb : a < 1) (hs : 0 ≤ σ) (hu : BaseCharge a u) :
    Integrable (singleJoint a σ u) := by
  have hm := hu.meas
  have hh : Measurable (singleJoint a σ u) := by unfold singleJoint kinetic; fun_prop
  let c := 1/(1-a)*(√(1-a^2))⁻¹
  apply (fiber_estimate hh (hu.finite.const_mul c) ?_).1
  filter_upwards [spectator_good ha hb hu] with k hk
  have hx := physical_line_eq ha hb hs u hk.2.1
  refine ⟨hx.1,hx.2.2.trans ?_⟩
  rw [integral_const_mul]
  unfold c
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hk.2.2 (one_div_nonneg.mpr (sub_pos.mpr hb).le)

theorem single_internal_lower (ha : 0 < a) (hb : a < 1) (hs : 0 ≤ σ) (hu : BaseCharge a u) :
    -oddInternal a u ≤ singleInternal a σ u := by
  obtain ⟨hi,hv⟩ := norm_fiber (single_joint_integrable ha hb hs hu)
  rw [oddInternal,singleInternal,← hv,← integral_neg]
  apply integral_mono_ae (odd_internal_bound ha hb hu).1.neg hi
  filter_upwards [spectator_good ha hb hu] with k hk
  have hh := odd_value_order ha hb (light_offset_nonneg ha k) hk.2.1 hs
  rw [(physical_line_eq ha hb hs u hk.2.1).2.1]
  exact (neg_le_neg hh.2.1).trans hh.2.2

lemma light_internal_bound {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hu : BaseCharge (lightMass r) u) :
    oddInternal (lightMass r) u ≤ 23/1000 * ∫ q, spectatorDensity (lightMass r) u q := by
  have h := critical_light_form hr he hu.meas hu.finite
  apply le_trans _ ((Complex.re_le_norm _).trans h.2)
  have hi := h.1
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  unfold oddInternal
  have ha := (critical_light hr he).1
  simp_rw [odd_line_eq ha]
  exact (integral_re hi.integral_prod_left).le

end
end Stability
