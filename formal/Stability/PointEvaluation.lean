import Stability.TwoColumns

/-! Evaluation at two arbitrary relative momenta, with the pair
variance on the right. No regularity assumption on the charge beyond
its weighted norm is used. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 640000

lemma sum_quadratic {A B M N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {x y : ℂ} (hx : ‖x‖^2 ≤ A*M) (hy : ‖y‖^2 ≤ B*N) :
    ‖x+y‖^2 ≤ (A+B)*(M+N) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  apply discriminant_bound
  intro t
  linarith only [quadratic_minorant hA hM hx t,quadratic_minorant hB hN hy t]

def evalKernel (ω : ℝ) (x y : Momentum) := pairKernel ω (x,y)+columnKernel ω x y/ω

def outKernel (ω : ℝ) (x y : Momentum) :=
  evalKernel ω x y/(pairDiagonal ω x*pairDiagonal ω y)

def outGram (ω a b : ℝ) (x y : Momentum) :=
  twoGram a b (outKernel ω x x) (outKernel ω x y) (outKernel ω y y)

variable {ω : ℝ} {u v : Momentum → ℂ}

lemma pair_action_sub (hω : 0 < ω) (hu : PairSlice ω u) (hv : PairSlice ω v)
    (x : Momentum) :
    action (pairKernel ω) (u-v) x = action (pairKernel ω) u x - action (pairKernel ω) v x := by
  simp only [action,Pi.sub_apply,smul_sub]
  exact integral_sub (pair_action_integrable hω hu x) (pair_action_integrable hω hv x)

theorem pair_evaluation (hω : 0 < ω) (hu : PairSlice ω u) (a b : ℝ) (x y : Momentum) :
    let M := twoGram a b (evalKernel ω x x) (evalKernel ω x y) (evalKernel ω y y)
    0 ≤ M ∧ ‖a • action (pairKernel ω) u x+b • action (pairKernel ω) u y‖^2 ≤
      M * pairVariance ω u := by
  have hv := (pair_outputs hω hu).1
  let v := pairOut ω u
  let M := twoGram a b (pairKernel ω (x,x)) (pairKernel ω (x,y)) (pairKernel ω (y,y))
  let N := twoGram a b (columnKernel ω x x) (columnKernel ω x y) (columnKernel ω y y)
  obtain ⟨hM,h₁⟩ := heat_evaluation hω (pair_slice_sub hu hv) a b x y
  obtain ⟨hN,h₂⟩ := direct_evaluation hω hv a b x y
  have he : twoGram a b (evalKernel ω x x) (evalKernel ω x y) (evalKernel ω y y) =
      M+N/ω := by
    unfold M N evalKernel twoGram
    ring
  have hp : 0 ≤ M+N/ω := add_nonneg hM (div_nonneg hN hω.le)
  have hi := pair_gram ω _ (pair_slice_sub hu hv).meas
  have hj : 0 ≤ ω*(∫ z, ‖v z‖^2) :=
    mul_nonneg hω.le (integral_nonneg fun _ => sq_nonneg _)
  have h₂' := h₂.trans_eq (show N * (∫ z, ‖v z‖^2) = N/ω*(ω*(∫ z, ‖v z‖^2)) by field_simp)
  have hq := (sum_quadratic hM (div_nonneg hN hω.le) hi hj h₁ h₂').trans
    (mul_le_mul_of_nonneg_left (pair_variance_lower hω hu) hp)
  have hx (s t : ℂ) (w r : ℂ) :
      a • (s-t)+b • (w-r)+(a • t+b • r) = a • s+b • w := by module
  rw [pair_action_sub hω hu hv,pair_action_sub hω hu hv,hx] at hq
  dsimp only
  rw [he]
  exact ⟨hp,hq⟩

theorem out_evaluation (hω : 0 < ω) (hu : PairSlice ω u) (a b : ℝ) (x y : Momentum) :
    0 ≤ outGram ω a b x y ∧
    ‖a • pairOut ω u x+b • pairOut ω u y‖^2 ≤ outGram ω a b x y * pairVariance ω u := by
  have he : outGram ω a b x y =
      twoGram (a*(pairDiagonal ω x)⁻¹) (b*(pairDiagonal ω y)⁻¹)
        (evalKernel ω x x) (evalKernel ω x y) (evalKernel ω y y) := by
    simp only [outGram,twoGram,outKernel,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,pairOut,pairOut,smul_smul,smul_smul]
  exact pair_evaluation hω hu _ _ x y

end
end Stability
