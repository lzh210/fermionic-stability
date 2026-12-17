import Stability.MassCompletion

/-! A reusable completeness statement for measurable weighted energies
whose weight is bounded away from zero. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

variable {X : Type*} [MeasureSpace X] {C : ℝ} {w : X → ℝ} {φ : X → ℂ}

def weightedCost (w : X → ℝ) (f : X → ℂ) := ∫ x, w x * ‖f x‖^2
def weightedLift (w : X → ℝ) (f : X → ℂ) (x : X) := √(w x) • f x

omit [MeasureSpace X] in
lemma weighted_lift_square (hw : ∀ x, 0 ≤ w x) (φ : X → ℂ) (x : X) :
    ‖weightedLift w φ x‖^2 = w x * ‖φ x‖^2 := by
  rw [weightedLift,amplitude_sq,sq_sqrt (hw x)]

lemma weighted_lift_mul (hw : ∀ x, 0 ≤ w x) (φ : X → ℂ) :
    weightedCost w φ = massNorm (weightedLift w φ) := by
  simp only [weightedCost,massNorm,weighted_lift_square hw]

omit [MeasureSpace X] in
lemma weighted_lift_sub (w : X → ℝ) (f g : X → ℂ) :
    weightedLift w (f-g) = weightedLift w f - weightedLift w g := by
  funext x
  rw [weightedLift,Pi.sub_apply,smul_sub]; rfl

lemma weighted_cost_L2 (hC : 0 < C) (hw : ∀ x, C ≤ w x)
    (hf : Measurable φ) (hi : Integrable (fun x => w x * ‖φ x‖^2)) :
    Integrable (fun x => ‖φ x‖^2) ∧ C*massNorm φ ≤ weightedCost w φ := by
  have hh (x : X) : C*‖φ x‖^2 ≤ w x*‖φ x‖^2 := mul_le_mul_of_nonneg_right (hw x) (sq_nonneg _)
  have hj : Integrable (fun x => ‖φ x‖^2) := by
    apply (hi.div_const C).mono' (hf.norm.pow_const _).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),le_div_iff₀ hC,mul_comm]
    exact hh x
  refine ⟨hj,?_⟩
  rw [weightedCost,massNorm,← integral_const_mul]
  exact integral_mono (hj.const_mul _) hi hh

theorem weighted_cost_complete (hC : 0 < C) (hw : ∀ x, C ≤ w x) (h : Measurable w)
    {u : ℕ → X → ℂ} (hm : ∀ n, Measurable (u n))
    (hi : ∀ n, Integrable (fun x => w x * ‖u n x‖^2)) (hc : EnergyCauchy (weightedCost w) u) :
    ∃ f : X → ℂ, Measurable f ∧ Integrable (fun x => w x * ‖f x‖^2) ∧
      Tendsto (fun n => weightedCost w (u n-f)) atTop (𝓝 0) ∧
      Tendsto (fun n => massNorm (u n-f)) atTop (𝓝 0) := by
  have hp := fun x => hC.trans_le (hw x)
  have hn := fun x => (hp x).le
  have hh : EnergyCauchy massNorm (fun n => weightedLift w (u n)) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun n h₁ m h₂ => ?_⟩
    rw [← weighted_lift_sub,← weighted_lift_mul hn]
    exact hN n h₁ m h₂
  obtain ⟨g,hg,hj,ht⟩ := mass_complete (f:=fun n => weightedLift w (u n))
    (fun n => h.sqrt.smul (hm n))
    (fun n => by simpa only [weighted_lift_square hn] using hi n) hh
  let f := fun x => (√(w x))⁻¹ • g x
  have he : weightedLift w f = g := by
    funext x
    exact smul_inv_smul₀ (Real.sqrt_pos.mpr (hp x)).ne' _
  have hf : Measurable f := h.sqrt.inv.smul hg
  have hk : Integrable (fun x => w x * ‖f x‖^2) := by
    apply hj.congr
    filter_upwards with x
    rw [← weighted_lift_square hn,he]
  have hl : Tendsto (fun n => weightedCost w (u n-f)) atTop (𝓝 0) := by
    simp_rw [weighted_lift_mul hn,weighted_lift_sub,he]
    exact ht
  refine ⟨f,hf,hk,hl,?_⟩
  have hb := hl.div_const C
  rw [zero_div] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => mass_norm_nonneg _)
  intro n
  apply (le_div_iff₀ hC).mpr
  rw [mul_comm]
  exact (weighted_cost_L2 hC hw ((hm n).sub hf)
    (weighted_sub h hn (hm n) hf (hi n) hk)).2

end
end Stability

