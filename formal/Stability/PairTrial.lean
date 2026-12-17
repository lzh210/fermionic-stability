import Stability.PairAction

/-! Both D⁻¹Ku and (D-ω)⁻¹Ku have finite energy. This allows
a variational test directly at the optimal diagonal multiplier. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

lemma action_measurable {K : Pair3 → ℝ} (hK : Measurable K)
    {u : Momentum → ℂ} (hu : Measurable u) : Measurable (action K u) := by
  have hh : Measurable (fun q : Pair3 => K q • u q.2) := by fun_prop
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

lemma schur_action_row {K : Pair3 → ℝ} {w r : Momentum → ℝ}
    (h : ExactRow volume K w r) {u : Momentum → ℂ} (hu : Measurable u)
    (hi : Integrable (fun x => r x*‖u x‖^2)) :
    ∀ᵐ x, ‖action K u x‖^2 ≤ r x*(∫ y, schurPart K w u (y,x)) := by
  have hj := (schur_exact_part h hu hi).1.prod_left_ae
  have hK := h.kernel
  filter_upwards [h.row,h.positive,hj] with x hr hx hn
  have he : ‖action K u x‖^2 ≤
      (∫ y, |K (x,y)| *w y/w x)*(∫ y, schurPart K w u (y,x)) := by
    apply (integral_quadratic (f:=fun y => K (x,y) • u y)
      (by apply Measurable.aestronglyMeasurable; fun_prop) (hr.1.div_const (w x)) hn ?_).2
    filter_upwards [h.positive] with y hy
    refine ⟨by positivity,schur_part_nonneg h.wnonneg _ _,?_⟩
    rw [norm_smul,Real.norm_eq_abs,schurPart]
    dsimp
    rw [h.symm y x]
    apply le_of_eq
    field_simp
  rwa [integral_div,hr.2,mul_div_cancel_right₀ _ hx.ne'] at he

def pairTrial (ω : ℝ) (u : Momentum → ℂ) (x : Momentum) :=
  (pairRow ω x)⁻¹ • action (pairKernel ω) u x

variable {ω : ℝ} {u : Momentum → ℂ}

lemma pair_out_meas (ω : ℝ) (hu : Measurable u) : Measurable (pairOut ω u) := by
  have hm := action_measurable (K:=pairKernel ω) (by unfold pairKernel; fun_prop) hu
  unfold pairOut pairDiagonal
  fun_prop

lemma pair_trial_meas (ω : ℝ) (hu : Measurable u) : Measurable (pairTrial ω u) := by
  have hm := action_measurable (K:=pairKernel ω) (by unfold pairKernel; fun_prop) hu
  unfold pairTrial pairRow pairDiagonal
  fun_prop

lemma pair_outputs (hω : 0 < ω) (hu : PairSlice ω u) :
    PairSlice ω (pairOut ω u) ∧ PairSlice ω (pairTrial ω u) := by
  have hi := (pair_row_integral hω.le hu.meas hu.finite).1
  have h := pair_exact_row hω.le
  have hj := (schur_exact_part h hu.meas hi).1.integral_prod_right
  have hh := schur_action_row h hu.meas hi
  have hv {g : Momentum → ℂ} (hm : Measurable g) (hw : Momentum → ℝ)
      (hl : ∀ x, pairRow ω x ≤ hw x)
      (he : ∀ x, g x = (hw x)⁻¹ • action (pairKernel ω) u x) : PairSlice ω g := by
    refine ⟨hm,?_⟩
    apply (hj.const_mul 4).mono'
    · apply Measurable.aestronglyMeasurable
      unfold pairDensity pairDiagonal; fun_prop
    filter_upwards [hh] with x hx
    have hD := pair_diagonal_pos hω x
    have hr := pair_row_pos hω x
    have hp := hr.trans_le (hl x)
    have hh' : 0 ≤ ∫ y, schurPart (pairKernel ω) (pairWeight ω) u (y,x) :=
      integral_nonneg (fun _ => schur_part_nonneg h.wnonneg _ _)
    rw [Real.norm_eq_abs,pairDensity,abs_of_nonneg (by positivity :
      0 ≤ pairDiagonal ω x*‖g x‖^2),he,norm_smul,Real.norm_of_nonneg (by positivity),
      mul_pow,inv_pow,← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hx hD.le).trans ?_
    have hm₁ := mul_le_mul_of_nonneg_right (pair_row_lower hω x) hr.le
    have hm₂ := pow_le_pow_left₀ hr.le (hl x) 2
    linarith only [mul_le_mul_of_nonneg_right hm₁ hh',mul_le_mul_of_nonneg_right hm₂ hh']
  exact ⟨hv (pair_out_meas _ hu.meas) (pairDiagonal ω) (fun x => sub_le_self _ hω.le) (fun _ => rfl),
    hv (pair_trial_meas _ hu.meas) (pairRow ω) (fun _ => le_rfl) (fun _ => rfl)⟩

end
end Stability
