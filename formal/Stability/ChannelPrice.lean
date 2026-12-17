import Stability.ChannelDual

/-! The exact adverse Schur price on six-dimensional charges. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 630000

def channelPrice (c : ℝ) (p : Pair3) :=
  singlePrice c (lightOffset c p.1) (p.2+lightShift c p.1)

def heavyFraction (b : ℝ) (p : Pair3) := heavyEnergy b p/homD b p
def heavyPrice (b : ℝ) (p : Pair3) := channelPrice (1-b) p.swap
def lightDebit (b : ℝ) (p : Pair3) := heavyD b*‖p.2‖^2/homD b p
def heavyGap (b : ℝ) (p : Pair3) := homD b p - heavyPrice b p - 3/40*lightDebit b p

variable {c b : ℝ} {u : Pair3 → ℂ}

lemma channel_price_meas (c : ℝ) : Measurable (channelPrice c) := by
  unfold channelPrice singlePrice singleX singleD hOne lightShift lightOffset
  fun_prop

lemma channel_price_finite (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) :
    Integrable (fun p => channelPrice c p*‖u p‖^2) := by
  apply ((spectator_cost_integrable hc hc' hu).const_mul (angularNorm c)).mono'
    ((channel_price_meas c).mul (hu.meas.norm.pow_const _)).aestronglyMeasurable
  filter_upwards with p
  obtain ⟨hn,hh⟩ := single_price_range hc hc' (light_offset_nonneg hc p.1) (p.2+lightShift c p.1)
  rw [Real.norm_eq_abs,channelPrice,abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  unfold spectatorEnergy bareD
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖u p‖)]

theorem channel_price_bound (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) :
    oddInternal c u ≤ cost6 (channelPrice c) u := by
  obtain ⟨hi,hv⟩ := norm_fiber (channel_price_finite hc hc' hu)
  rw [cost6,← hv]
  apply integral_mono_ae (odd_internal_bound hc hc' hu).1 hi
  filter_upwards [spectator_good hc hc' hu] with k hk
  apply (odd_shift_bound hc hc' (light_offset_nonneg hc k) hk.2.1).trans_eq
  rw [singleCost,← integral_add_right_eq_self
    (fun x => singlePrice c (lightOffset c k) x * ‖spectatorLine c u k x‖^2)
    (lightShift c k)]
  simp only [channelPrice,spectatorLine,add_sub_cancel_right]

lemma heavy_price_rep (_hb : 0 < b) (ha : b < 1) (p : Pair3) :
    heavyPrice b p = homD b p * hOne (tangent (1-b)) (heavyFraction b p) := by
  have he : singleD (1-b) (lightOffset (1-b) p.swap.1)
      (p.swap.2+lightShift (1-b) p.swap.1) = homD b p :=
    (shifted_D (sub_pos.mpr ha) _ _).trans (homD_flip b p)
  rw [heavyPrice,channelPrice,singlePrice,singleX,he]
  rfl

theorem heavy_price_estimate (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (fun p => heavyPrice b p*‖u p‖^2) ∧
    oddInternal (1-b) (u ∘ Prod.swap) ≤ cost6 (heavyPrice b) u := by
  have hi := channel_price_finite (sub_pos.mpr ha) (sub_lt_self 1 hb) (base_flip hu)
  have hh := channel_price_bound (sub_pos.mpr ha) (sub_lt_self 1 hb) (base_flip hu)
  refine ⟨?_,hh.trans_eq (cost6_flip (heavyPrice b) u)⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  exact hi.swap

lemma debit_square (hb : 0 < b) (ha : b < 1) {p : Pair3} (hp : 0 < homD b p) :
    lightDebit b p = homD b p*(1-heavyFraction b p^2) := by
  rw [lightDebit,heavyFraction]
  field_simp
  linarith only [heavy_energy_sq hb ha p]

lemma heavy_fraction_range (hb : 0 < b) (ha : b < 1) :
    ∀ᵐ p, 0 < homD b p ∧ heavyFraction b p ∈ Ico (0:ℝ) 1 := by
  have h₁ := homD_ae_positive hb ha
  rw [Measure.volume_eq_prod] at h₁ ⊢
  filter_upwards [h₁,Measure.quasiMeasurePreserving_snd.ae momentum_ne_zero] with p hp hq
  refine ⟨hp,div_nonneg (heavy_energy_nonneg _ _) hp.le,(div_lt_one hp).mpr ?_⟩
  have ht : 0 < heavyD b := by unfold heavyD; exact div_pos (by linarith) (by linarith)
  have hs : 0 < heavyD b*‖p.2‖^2 := by positivity
  nlinarith [heavy_energy_sq hb ha p]

lemma debit_integrable (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (fun p => lightDebit b p * ‖u p‖^2) := by
  apply dominated_density hu
  · have hh := homD_measurable b
    unfold lightDebit; fun_prop
  filter_upwards [heavy_fraction_range hb ha] with p h
  obtain ⟨hp,h₁,h₂⟩ := h
  rw [debit_square hb ha hp,abs_of_nonneg (mul_nonneg hp.le (by nlinarith))]
  exact mul_le_of_le_one_right hp.le (sub_le_self _ (sq_nonneg _))

lemma gap_factor (hb : 0 < b) (ha : b < 1) {p : Pair3} (hp : 0 < homD b p) :
    heavyGap b p = homD b p *
      (rowG (heavyFraction b p) - hOne (tangent (1-b)) (heavyFraction b p)) := by
  rw [heavyGap,debit_square hb ha hp,heavy_price_rep hb ha,rowG]
  ring

end
end Stability
