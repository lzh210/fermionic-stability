import Stability.PairEven

/-! Domination of the shifted double-exchange integral by the
homogeneous even operator. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 800000

def relativeEnergy (b : ℝ) (p : Pair3) := ‖((pairChange b).symm p).2‖
def relativeSigned (b s : ℝ) (p : Pair3) := signedPrice s (relativeEnergy b p) (homD b p)

variable {b σ s : ℝ} {u : Pair3 → ℂ}

lemma pair_shifted_integrable (hb : 0 < b) (ha : b < 1) (hs : 0 ≤ σ)
    (hi : Integrable (internalDiagonal b σ u)) :
    Integrable (pairD (centerOmega b σ) (pairCharge b u)) := by
  apply ((preserving_pair_change b).integrable_comp_of_integrable hi).congr
  filter_upwards with p
  rcases p with ⟨S,q⟩
  rw [Function.comp_apply,internalDiagonal,pair_change_shift hb ha hs]
  rfl

lemma pair_signed_transform (hb : 0 < b) (ha : b < 1) (s : ℝ) (u : Charge) (p : Pair3) :
    relativeSigned b s (pairChange b p) * ‖u (pairChange b p)‖^2 =
      pairSignedPrice (centerOmega b 0) s p * ‖pairCharge b u p‖^2 := by
  rcases p with ⟨S,q⟩
  rw [relativeSigned,relativeEnergy,MeasurableEquiv.symm_apply_apply,pair_change_D hb ha]
  rfl

theorem pair_signed_internal (hb : 0 < b) (ha : b < 1) (hs : 0 < s) (hu : BaseCharge b u) :
    Integrable (fun q => relativeSigned b s q * ‖u q‖^2) ∧
    adversePair b u ≤ cost6 (relativeSigned b s) u := by
  have hm := pair_charge_measurable b hu.meas
  have hi := pair_density_integrable hb ha hu
  have hj := pair_signed_integrable (center_omega_measurable _ _) hs hm hi
  have hh := (pair_line_signed (center_omega_measurable _ _) (center_omega_even _ _)
    hs hm hi).2
  constructor
  · rw [← (preserving_pair_change b).integrable_comp_emb (pairChange b).measurableEmbedding]
    apply hj.congr
    exact Eventually.of_forall fun p => (pair_signed_transform hb ha s u p).symm
  rw [cost6,← (preserving_pair_change b).integral_comp']
  simp only [pair_signed_transform hb ha]
  exact hh

theorem double_internal_upper (hb : 0 < b) (ha : b < 1) (hs : 0 ≤ σ)
    (hu : BaseCharge b u) (hi : Integrable (internalDiagonal b σ u)) :
    doubleInternal (1-b) σ u ≤ adversePair b u := by
  let W := centerOmega b 0
  let V := centerOmega b σ
  let U := pairCharge b u
  have hU := pair_charge_measurable b hu.meas
  have h₀ := pair_density_integrable hb ha hu
  have h₁ := pair_shifted_integrable hb ha hs hi
  have hd := (double_exchange_identity (center_omega_measurable _ _)
    (fun _ => Real.sqrt_nonneg _) (center_omega_even _ _) hU h₁).1
  have hp := (pair_line_signed (center_omega_measurable _ _) (center_omega_even _ _)
    zero_lt_one hU h₀).1
  rw [double_integral_identity hb ha hs,← (norm_fiber hd).2]
  apply integral_mono_ae (norm_fiber hd).1 hp
  filter_upwards [pair_good (center_omega_even _ _) hU h₀,
    pair_good (center_omega_even _ _) hU h₁] with S hw hv
  have hδ : W S ^2 ≤ V S ^2 := by
    unfold W V
    rw [center_omega_sq hb ha le_rfl,center_omega_sq hb ha hs]
    linarith
  have hv' : 0 ≤ V S := Real.sqrt_nonneg _
  have hn := pair_gram (V S) _ (pair_half_slices hv.1 hv.2).2.meas
  have hle := pair_slice_order (pair_half_slices hw.1 hw.2).1 (pair_half_slices hv.1 hv.2).1 hδ
  exact (pair_slice_parity hv' hv.1 hv.2).le.trans ((sub_le_self _ hn).trans hle)

end
end Stability
