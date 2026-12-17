import Stability.PairResponse

/-! Integrated bounds for the residual of the even pair operator. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

variable {b : ℝ} {u : Pair3 → ℂ}

lemma paired_diagonal_identity (hb : 0 < b) (ha : b < 1) (u : Charge) :
    (∫ p, pairD (centerOmega b 0) (pairCharge b u) p) = cost6 (homD b) u := by
  rw [cost6,← (preserving_pair_change b).integral_comp' (fun p => homD b p * ‖u p‖^2)]
  apply integral_congr_ae
  filter_upwards with p
  rcases p with ⟨S,q⟩
  rw [pair_change_D hb ha]
  rfl

lemma response_diagonal (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (fun S => ∫ x, pairDensity (centerOmega b 0 S)
      (pairOut (centerOmega b 0 S) (pairSym b u S)) x) ∧
    (∫ S, ∫ x, pairDensity (centerOmega b 0 S) (pairOut (centerOmega b 0 S) (pairSym b u S)) x) =
      cost6 (homD b) (response b u) := by
  obtain ⟨hi,he⟩ := norm_fiber (response_diagonal_finite hb ha hu)
  rw [← paired_diagonal_identity hb ha,response_charge]
  exact ⟨hi,he⟩

theorem residual_integral (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (pairResidual b u) ∧ (∫ S, pairResidual b u S) = variance6 b u := by
  obtain ⟨hi,he⟩ := response_diagonal hb ha hu
  have hj := pair_line_finite hb ha hu
  refine ⟨hj.sub hi,?_⟩
  exact (integral_sub hj hi).trans (by rw [he]; rfl)

lemma residual_nonneg (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    ∀ᵐ S, 0 ≤ pairResidual b u S :=
  (pair_sym_good hb ha hu).mono fun _ hs => pair_variance_nonnegative hs.1 hs.2

lemma variance6_nonneg (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    0 ≤ variance6 b u := by
  rw [← (residual_integral hb ha hu).2]
  exact integral_nonneg_of_ae (residual_nonneg hb ha hu)

theorem response_gap_le_variance (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    pairDefect b (response b u) ≤ variance6 b u := by
  obtain ⟨hi,hi'⟩ := response_diagonal hb ha hu
  obtain ⟨hj,hj'⟩ := residual_integral hb ha hu
  have hh := pair_line_finite hb ha (response_base hb ha hu)
  rw [pairDefect,adversePair,← hi',← hj',← integral_sub hi hh]
  apply integral_mono_ae (hi.sub hh) hj
  filter_upwards [pair_sym_good hb ha hu] with S hs
  have hp := pair_gram (centerOmega b 0 S) _ (pair_slice_sub hs.2 (pair_outputs hs.1 hs.2).1).meas
  rw [Pi.sub_apply]
  change _ - formValue volume (pairKernel (centerOmega b 0 S)) (pairSym b (response b u) S) ≤ _
  rw [response_sym,pairResidual,pair_variance_identity hs.1 hs.2]
  exact le_add_of_nonneg_left hp

lemma penalty_transform (hb : 0 < b) (ha : b < 1) (p : Pair3) :
    internalPenalty b (pairChange b p) = varianceWeight (centerOmega b 0 p.1) p.2 := by
  rcases p with ⟨S,x⟩
  have he : internalOmega b (pairChange b (S,x)) = centerOmega b 0 S := by
    change centerOmega b 0 (((pairChange b).symm (pairChange b (S,x))).1) = _
    rw [MeasurableEquiv.symm_apply_apply]
  rw [internalPenalty,he,pair_change_D hb ha]
  rfl

lemma internal_penalty_meas (b : ℝ) : Measurable (internalPenalty b) := by
  have hm := homD_measurable b
  have hw := center_omega_measurable b 0
  unfold internalPenalty internalOmega
  fun_prop

def pairPenaltyDensity (b : ℝ) (u : Charge) (p : Pair3) :=
  varianceWeight (centerOmega b 0 p.1) p.2 * ‖pairResponse b u p‖^2

lemma penalty_density_meas (b : ℝ) (hu : BaseCharge b u) : Measurable (pairPenaltyDensity b u) := by
  have hh := center_omega_measurable b 0
  have hm := pair_response_meas b hu.meas
  unfold pairPenaltyDensity varianceWeight pairRow pairDiagonal; fun_prop

lemma penalty_density_ae (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    ∀ᵐ S, (∀ᵐ y, 0 ≤ pairPenaltyDensity b u (S,y)) ∧ Integrable (fun y => pairPenaltyDensity b u (S,y)) ∧
      (∫ y, pairPenaltyDensity b u (S,y)) ≤ pairResidual b u S := by
  filter_upwards [pair_sym_good hb ha hu] with S hS
  simp only [pairPenaltyDensity,pairResponse,pairResidual]
  refine ⟨Eventually.of_forall (fun y => ?_),pair_variance_weight hS.1 hS.2⟩
  rw [varianceWeight]
  exact mul_nonneg (div_nonneg (mul_nonneg hS.1.le (pair_diagonal_pos hS.1 y).le)
    (pair_row_pos hS.1 y).le) (sq_nonneg _)

lemma pair_penalty_bound (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (pairPenaltyDensity b u) ∧ (∫ p, pairPenaltyDensity b u p) ≤ variance6 b u := by
  obtain ⟨hi,hv⟩ := residual_integral hb ha hu
  rw [← hv]
  exact nonnegative_fiber (penalty_density_meas b hu) hi (penalty_density_ae hb ha hu)

theorem response_penalty (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (fun p => internalPenalty b p*‖response b u p‖^2) ∧
    cost6 (internalPenalty b) (response b u) ≤ variance6 b u := by
  let f := fun p => internalPenalty b p*‖response b u p‖^2
  have he : (f ∘ pairChange b) = pairPenaltyDensity b u := by
    funext p
    change internalPenalty b (pairChange b p) * ‖pairCharge b (response b u) p‖^2 = _
    rw [response_charge,penalty_transform hb ha]
    rfl
  change Integrable f ∧ (∫ p, f p) ≤ _
  rw [← (preserving_pair_change b).integrable_comp_emb (pairChange b).measurableEmbedding,
    ← (preserving_pair_change b).integral_comp' f]
  change Integrable (f ∘ pairChange b) ∧ (∫ p, (f ∘ pairChange b) p) ≤ _
  rw [he]
  exact pair_penalty_bound hb ha hu

end
end Stability
