import Stability.QuadraticDomain

/-! The pair variance bounds two different quantities. One is a
quadratic remainder plus the Omega weighted norm. The other is the
stronger multiplier that results from an optimized diagonal trial. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def varianceWeight (ω : ℝ) (x : Momentum) := ω*pairDiagonal ω x/pairRow ω x

variable {ω : ℝ} {u v : Momentum → ℂ}

lemma pair_difference (hω : 0 < ω) (hu : PairSlice ω u) (hv : PairSlice ω v) :
    formValue volume (pairKernel ω) (u-v) =
      formValue volume (pairKernel ω) u + formValue volume (pairKernel ω) v -
      2*(∫ x, pairDiagonal ω x * ⟪v x,pairOut ω u x⟫) := by
  have hi {g h : Momentum → ℂ} (hg : PairSlice ω g) (hh : PairSlice ω h) :=
    (pair_mixed_bound hω.le hg.meas hh.meas hg.finite hh.finite).1
  rw [pair_regular_value (pair_slice_sub hu hv),pair_regular_value hu,pair_regular_value hv]
  have he : mixedPair (pairKernel ω) (u-v) (u-v) =
      (mixedPair (pairKernel ω) u u+mixedPair (pairKernel ω) v v) -
      (mixedPair (pairKernel ω) u v+mixedPair (pairKernel ω) v u) :=
    funext (mixed_diff _ _ _)
  rw [he,integral_sub' ((hi hu hu).add (hi hv hv)) ((hi hu hv).add (hi hv hu)),
    integral_add' (hi hu hu) (hi hv hv),integral_add' (hi hu hv) (hi hv hu),
    mixed_pair_swap ω u v,(pair_action_integral hω hv hu).2]
  ring

lemma pair_row_form (hω : 0 < ω) (hu : PairSlice ω u) :
    formValue volume (pairKernel ω) u ≤ ∫ x, pairRow ω x * ‖u x‖^2 := by
  have hs := (pair_square hω.le hu.meas hu.meas hu.finite hu.finite).2.2
  have hn : 0 ≤ ∫ p, schurRemainder (pairKernel ω) (pairWeight ω) u u p :=
    integral_nonneg (pair_remainder_nonneg _ _ _)
  rw [pair_regular_value hu,(pair_row_integral hω.le hu.meas hu.finite).2]
  linarith

theorem pair_variance_identity (hω : 0 < ω) (hu : PairSlice ω u) :
    pairVariance ω u =
    formValue volume (pairKernel ω) (u-pairOut ω u) +
      ((∫ x, pairDensity ω (pairOut ω u) x) - formValue volume (pairKernel ω) (pairOut ω u)) := by
  rw [pairVariance,pair_difference hω hu (pair_outputs hω hu).1]
  simp only [real_inner_self_eq_norm_sq,pairDensity]
  ring

theorem pair_variance_lower (hω : 0 < ω) (hu : PairSlice ω u) :
    formValue volume (pairKernel ω) (u-pairOut ω u) +
    ω*(∫ x, ‖pairOut ω u x‖^2) ≤ pairVariance ω u := by
  have ho := (pair_outputs hω hu).1
  have hh := pair_row_form hω ho
  rw [(pair_row_integral hω.le ho.meas ho.finite).2] at hh
  simp only [omegaDensity,integral_const_mul] at hh
  rw [pair_variance_identity hω hu]
  linarith only [hh]

theorem pair_variance_nonnegative (hω : 0 < ω) (hu : PairSlice ω u) :
    0 ≤ pairVariance ω u := by
  have hi := pair_slice_sub hu (pair_outputs hω hu).1
  exact (add_nonneg (pair_gram ω _ hi.meas)
    (mul_nonneg hω.le (integral_nonneg (fun _ => sq_nonneg _)))).trans (pair_variance_lower hω hu)

lemma pair_out_trial (hω : 0 < ω) (u : Momentum → ℂ) (x : Momentum) :
    pairRow ω x • pairTrial ω u x = pairDiagonal ω x • pairOut ω u x := by
  rw [pairTrial,smul_inv_smul₀ (pair_row_pos hω x).ne',pair_action_out hω]

lemma pair_trial_value (hω : 0 < ω) (u : Momentum → ℂ) (x : Momentum) :
    pairDiagonal ω x * ⟪pairTrial ω u x,pairOut ω u x⟫ =
      pairRow ω x * ‖pairTrial ω u x‖^2 := by
  rw [← real_inner_smul_right,← pair_out_trial hω,real_inner_smul_right,
    real_inner_self_eq_norm_sq]

lemma pair_trial_density (hω : 0 < ω) (u : Momentum → ℂ) (x : Momentum) :
    pairRow ω x * ‖pairTrial ω u x‖^2 - pairDensity ω (pairOut ω u) x =
      varianceWeight ω x * ‖pairOut ω u x‖^2 := by
  have hd := pair_diagonal_pos hω x
  have hr := pair_row_pos hω x
  have he := congrArg (fun z : ℂ => ‖z‖^2) (pair_out_trial hω u x)
  simp only [norm_smul,Real.norm_of_nonneg hd.le,Real.norm_of_nonneg hr.le,mul_pow] at he
  rw [pairDensity,varianceWeight,div_mul_eq_mul_div,eq_div_iff hr.ne']
  unfold pairRow at he ⊢
  linarith only [he]

theorem pair_variance_weight (hω : 0 < ω) (hu : PairSlice ω u) :
    Integrable (fun x => varianceWeight ω x * ‖pairOut ω u x‖^2) ∧
    (∫ x, varianceWeight ω x * ‖pairOut ω u x‖^2) ≤ pairVariance ω u := by
  obtain ⟨ho,ht⟩ := pair_outputs hω hu
  have hj := (pair_row_integral hω.le ht.meas ht.finite).1
  have hh := pair_gram ω _ (pair_slice_sub hu ht).meas
  rw [pair_difference hω hu ht] at hh
  simp_rw [pair_trial_value hω] at hh
  simp_rw [← pair_trial_density hω]
  refine ⟨hj.sub ho.finite,?_⟩
  rw [integral_sub hj ho.finite,pairVariance]
  linarith only [hh,pair_row_form hω ht]

end
end Stability
