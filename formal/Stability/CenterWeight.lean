import Stability.CenterAverage

/-! A normalized Cauchy weight in the center variable. The parameter
r is the physical scale in units of the spectator radius. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 590000

def centerMass (r : ℝ) (k : Momentum) := 2*π^2/(r*‖k‖)
def centerWeight (r : ℝ) (k S : Momentum) :=
  resolventProduct 0 (r*‖k‖) S / centerMass r k
def centerMultiplier (r : ℝ) (k S : Momentum) :=
  centerMass r k * (‖S‖^2*(‖S‖^2+(r*‖k‖)^2))

def centerCost (c d e r : ℝ) (S : Momentum) (p : Pair3) :=
  centerMultiplier r p.1 S * actionPrice c d e p * intensity c p S
def KernelEstimate (c d e r C : ℝ) : Prop :=
  ∀ S : Momentum, S ≠ 0 → Integrable (centerCost c d e r S) ∧
    (∫ p, centerCost c d e r S p) ≤ C

variable {c d e r : ℝ} {k S : Momentum} {f : Pair3 → ℂ}

lemma center_weight_one (hr : 0 < r) (hk : k ≠ 0) :
    Integrable (centerWeight r k) ∧ (∫ S, centerWeight r k S) = 1 := by
  have ht : 0 < r*‖k‖ := by positivity
  obtain ⟨hi,hv⟩ := resolvent_integral (a:=0) le_rfl ht
  refine ⟨hi.div_const _,?_⟩
  unfold centerWeight
  rw [integral_div,hv,zero_add,centerMass,div_self (by positivity)]

lemma center_weight_inverse (hr : 0 < r) (hk : k ≠ 0) (hS : S ≠ 0) :
    0 ≤ centerWeight r k S ∧ centerWeight r k S * centerMultiplier r k S = 1 := by
  unfold centerWeight resolventProduct centerMultiplier centerMass
  rw [zero_pow (by decide : 2 ≠ 0),add_zero]
  refine ⟨by positivity,?_⟩
  field_simp

lemma action_price_nonneg (hc : 0 < c) (hc' : c < 1) (hd : 0 < d) (he : 0 ≤ e) :
    ∀ᵐ p, 0 ≤ actionPrice c d e p := by
  have h := omega_internal_bounds hc hc'
  rw [Measure.volume_eq_prod] at h ⊢
  filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero] with p hp hk
  have hD := hp.1.trans hp.2
  have hL : 0 < lightOffset c p.1 := by unfold lightOffset; positivity
  have hi : 0 ≤ 34/25*(homD c p/lightOffset c p.1)-27/100/homD c p := by
    rw [sub_nonneg]
    field_simp
    linarith only [shifted_light_squares hc hc' p,sq_nonneg (spectatorEnergy c p),hL]
  rw [actionPrice,dualPrice]
  exact add_nonneg
    (div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp.1 hp.2.le)) (by positivity))
    (mul_nonneg he hi)

lemma action_price_meas (c d e : ℝ) : Measurable (actionPrice c d e) := by
  have := homD_measurable c
  have := center_omega_measurable c 0
  unfold actionPrice dualPrice internalOmega lightOffset
  fun_prop

lemma center_cost_meas (c d e r : ℝ) : Measurable (Function.uncurry (centerCost c d e r)) := by
  have := action_price_meas c d e
  have := intensity_meas c
  unfold Function.uncurry centerCost centerMultiplier centerMass
  fun_prop

lemma residual_meas (c : ℝ) (hf : Measurable f) : Measurable (pairResidual c f) := by
  have hh := pair_response_meas c hf
  have hw := center_omega_measurable c 0
  have hm : Measurable (pairD (centerOmega c 0) (pairResponse c f)) := by
    unfold pairD pairDensity pairDiagonal; fun_prop
  exact (pair_line_meas hw (pair_charge_measurable c hf)).sub
    hm.stronglyMeasurable.integral_prod_right'.measurable

lemma center_cost_nonneg (hc : 0 < c) (hc' : c < 1) (hr : 0 < r)
    {p : Pair3} (hp : 0 ≤ actionPrice c d e p) (hs : S ≠ 0) : 0 ≤ centerCost c d e r S p := by
  exact mul_nonneg (mul_nonneg (by unfold centerMultiplier centerMass; positivity) hp)
    (intensity_nonneg hc hc' hs p)

end
end Stability
