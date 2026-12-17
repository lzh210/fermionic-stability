import Stability.CenterWeight

/-! From the scalar kernel estimate to the weighted norm of the
composition of the two exchange operators. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 680000

def weightedKernel (c d e r : ℝ) (f : Charge) (q : Momentum × Pair3) :=
  pairResidual c f q.1 * centerCost c d e r q.1 q.2

variable {c d e r C : ℝ} {f : Pair3 → ℂ}

lemma weighted_kernel_integral (hc : 0 < c) (hc' : c < 1) (hd : 0 < d) (he : 0 ≤ e)
    (hr : 0 < r) (hf : BaseCharge c f) (est : KernelEstimate c d e r C) :
    Integrable (weightedKernel c d e r f) ∧
    (∫ q, weightedKernel c d e r f q) ≤ C * variance6 c f := by
  obtain ⟨hi,hv⟩ := residual_integral hc hc' hf
  have hm : Measurable (weightedKernel c d e r f) :=
    ((residual_meas c hf.meas).comp measurable_fst).mul (center_cost_meas _ _ _ _)
  rw [← hv,← integral_const_mul]
  apply nonnegative_fiber hm (hi.const_mul C)
  filter_upwards [momentum_ne_zero,residual_nonneg hc hc' hf] with S hS hn
  refine ⟨?_,(est S hS).1.const_mul (pairResidual c f S),?_⟩
  · filter_upwards [action_price_nonneg hc hc' hd he] with p hp
    exact mul_nonneg hn (center_cost_nonneg hc hc' hr hp hS)
  simp only [weightedKernel,integral_const_mul]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (est S hS).2 hn

lemma link_square (hc : 0 < c) (hc' : c < 1) (hr : 0 < r)
    (hf : BaseCharge c f) {p : Pair3} (hk : p.1 ≠ 0) (hp : 0 ≤ actionPrice c d e p) :
    ∀ᵐ S, 0 ≤ centerWeight r p.1 S ∧ 0 ≤ weightedKernel c d e r f (S,p) ∧
    ‖√(actionPrice c d e p) • linkAverage c f p S‖^2 ≤
      centerWeight r p.1 S * weightedKernel c d e r f (S,p) := by
  filter_upwards [momentum_ne_zero,residual_nonneg hc hc' hf,intensity_estimate hc hc' hf p]
    with S hS hv hs
  obtain ⟨hw,hw'⟩ := center_weight_inverse hr hk hS
  refine ⟨hw,mul_nonneg hv (center_cost_nonneg hc hc' hr hp hS),?_⟩
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hp]
  apply (mul_le_mul_of_nonneg_left hs.2 hp).trans_eq
  simp only [weightedKernel,centerCost]
  linear_combination -(actionPrice c d e p * intensity c p S * pairResidual c f S) * hw'

theorem weighted_kernel_action (hc : 0 < c) (hc' : c < 1) (hr : 0 < r)
    (hf : BaseCharge c f) {p : Pair3} (hk : p.1 ≠ 0) (hp : 0 ≤ actionPrice c d e p)
    (hi : Integrable (fun S => weightedKernel c d e r f (S,p))) :
    actionDensity c d e f p ≤ ∫ S, weightedKernel c d e r f (S,p) := by
  obtain ⟨hj,hv⟩ := center_weight_one hr hk
  have hm : Measurable (fun S => √(actionPrice c d e p) • linkAverage c f p S) :=
    measurable_const.smul (link_average_meas _ hf.meas p)
  have h := (integral_quadratic hm.aestronglyMeasurable hj hi (link_square hc hc' hr hf hk hp)).2
  rw [integral_smul,norm_smul,mul_pow,Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt hp,hv,one_mul] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (link_average_norm c f p) 2) hp).trans h

lemma action_density_meas (hc : 0 < c) (hc' : c < 1) (hf : BaseCharge c f) (d e : ℝ) :
    Measurable (actionDensity c d e f) :=
  (action_price_meas _ _ _).mul
    ((channel_action_meas _ (response_base hc hc' hf).meas).norm.pow_const _)

theorem action_of_kernel (hc : 0 < c) (hc' : c < 1) (hd : 0 < d) (he : 0 ≤ e)
    (hr : 0 < r) (est : KernelEstimate c d e r C) : ActionEstimate c d e C := by
  intro f hf
  obtain ⟨hi,hv⟩ := weighted_kernel_integral hc hc' hd he hr hf est
  rw [Measure.volume_eq_prod] at hi hv
  have hm := action_density_meas hc hc' hf d e
  have hk : ∀ᵐ p : Pair3, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero
  have hj : ∀ᵐ p, ‖actionDensity c d e f p‖ ≤ ∫ S, weightedKernel c d e r f (S,p) := by
    filter_upwards [hk,action_price_nonneg hc hc' hd he,hi.prod_left_ae] with p hp h₁ h₂
    rw [Real.norm_of_nonneg (show 0 ≤ actionDensity c d e f p from mul_nonneg h₁ (sq_nonneg _))]
    exact weighted_kernel_action hc hc' hr hf hp h₁ h₂
  have hg := hi.integral_prod_right.mono' hm.aestronglyMeasurable hj
  refine ⟨hg,?_⟩
  rw [integral_prod_symm _ hi] at hv
  exact (integral_mono_ae hg hi.integral_prod_right
    (hj.mono fun _ h => (le_abs_self _).trans h)).trans hv

end
end Stability
