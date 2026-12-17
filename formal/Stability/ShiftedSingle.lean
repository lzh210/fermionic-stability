import Stability.InternalSingle

/-! Homogeneous and signed price estimates in the common spectator
variables p,k. A is the sum of the two adverse single exchanges. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

def singleSigned (a s : ℝ) (q : Pair3) :=
  signedPrice s (spectatorEnergy a q) (homD a q)
def heavyEnergy (b : ℝ) (q : Pair3) := spectatorEnergy (1-b) q.swap
def heavySigned (b s : ℝ) (q : Pair3) := signedPrice s (heavyEnergy b q) (homD b q)
def adverseSingle (b : ℝ) (u : Charge) :=
  oddInternal (1-b) (u ∘ Prod.swap) + oddInternal b u

variable {a b s : ℝ} {u : Pair3 → ℂ}

lemma spectator_measurable (a : ℝ) : Measurable (spectatorEnergy a) := by
  unfold spectatorEnergy bareD lightShift
  fun_prop

lemma spectator_positive (ha : 0 < a) (hb : a < 1) :
    ∀ᵐ q, 0 < spectatorEnergy a q := by
  have hp : 0 < 1-a^2 := by nlinarith
  have h := (MeasurePreserving.id (volume : Measure Momentum)).skew_product
    (g:=fun k x => x+lightShift a k)
    (by unfold Function.uncurry lightShift; fun_prop)
    (Eventually.of_forall fun k => (measurePreserving_add_right volume (lightShift a k)).map_eq)
  rw [Measure.volume_eq_prod]
  filter_upwards [h.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae momentum_ne_zero)] with q hq
  exact mul_pos (Real.sqrt_pos.mpr hp) (norm_pos_iff.mpr hq)

lemma single_signed_integrable (ha : 0 < a) (hb : a < 1) (hs : 0 < s)
    (hu : BaseCharge a u) : Integrable (fun q => singleSigned a s q*‖u q‖^2) :=
  signed_price_integrable hs (spectator_measurable a) (homD_measurable a)
    ((spectator_positive ha hb).mono fun q h => ⟨h,shifted_bare ha hb q⟩) hu.meas hu.finite

theorem odd_signed_price (ha : 0 < a) (hb : a < 1) (he : angularNorm a = 1)
    (hs : 0 < s) (hu : BaseCharge a u) :
    oddInternal a u ≤ cost6 (singleSigned a s) u := by
  apply (integral_fiber_bound (odd_line_measurable a hu.meas)
    (single_signed_integrable ha hb hs hu) ?_).2
  filter_upwards [spectator_good ha hb hu,odd_line_nonneg ha hb hu] with k hk hn
  have h := heavy_signed_bound ha hb he (light_offset_nonneg ha k) hs hk.2.1 hk.1
  rw [abs_of_nonneg hn]
  apply h.2.trans_eq
  rw [singleCost,← integral_add_right_eq_self
    (fun x => heavyShiftPrice a (lightOffset a k) s x * ‖spectatorLine a u k x‖^2)
    (lightShift a k)]
  simp only [heavyShiftPrice,spectatorLine,shifted_D ha,add_sub_cancel_right,singleSigned,
    spectatorEnergy,homD]

lemma heavy_bare_bound (hb : 0 < b) (ha : b < 1) (he : angularNorm (1-b) = 1)
    (hu : BaseCharge b u) :
    oddInternal (1-b) (u ∘ Prod.swap) ≤ cost6 (heavyEnergy b) u := by
  have h := (odd_internal_bound (sub_pos.mpr ha) (sub_lt_self _ hb) (base_flip hu)).2.2
  rw [he,one_mul] at h
  apply h.trans_eq
  exact cost6_flip (heavyEnergy b) u

theorem heavy_signed_internal (hb : 0 < b) (ha : b < 1) (he : angularNorm (1-b) = 1)
    (hs : 0 < s) (hu : BaseCharge b u) :
    Integrable (fun q => heavySigned b s q * ‖u q‖^2) ∧
    oddInternal (1-b) (u ∘ Prod.swap) ≤ cost6 (heavySigned b s) u := by
  have h₀ := sub_pos.mpr ha
  have h₁ := sub_lt_self 1 hb
  have hi := single_signed_integrable h₀ h₁ hs (base_flip hu)
  have hg := odd_signed_price h₀ h₁ he hs (base_flip hu)
  have hv : (fun q : Pair3 => singleSigned (1-b) s q.swap*‖u q.swap.swap‖^2) =
      fun q => heavySigned b s q*‖u q‖^2 := by
    funext q
    rw [singleSigned,heavySigned,homD_flip,Prod.swap_swap]
    rfl
  refine ⟨?_,hg.trans_eq ?_⟩
  · rw [← hv,Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod] at hi
    exact hi.swap
  unfold cost6
  rw [← hv,Measure.volume_eq_prod]
  exact (integral_prod_swap (fun q => singleSigned (1-b) s q*‖u q.swap‖^2)).symm

end
end Stability
