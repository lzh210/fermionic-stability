import Stability.InternalVariance

/-! The cross term in the diagonal norm with the even component
equals the adverse pair form. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 610000

def responseCross (b : ℝ) (u : Charge) (p : Pair3) :=
  pairDiagonal (centerOmega b 0 p.1) p.2 * ⟪pairCharge b u p,pairResponse b u p⟫

variable {b : ℝ} {u : Pair3 → ℂ}

lemma response_polarization (b : ℝ) (u : Charge) (p : Pair3) :
    responseCross b u p = ((pairD (centerOmega b 0) (pairCharge b u) +
      pairD (centerOmega b 0) (pairCharge b (response b u)) -
      pairD (centerOmega b 0) (pairCharge b (u-response b u))) p)/2 := by
  have he : pairCharge b (u-response b u) = pairCharge b u-pairCharge b (response b u) := rfl
  rw [he,response_charge]
  simp only [responseCross,pairD,pairDensity,Pi.sub_apply,Pi.add_apply,norm_sub_sq_real]
  ring

lemma response_cross_integral (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (responseCross b u) ∧
    (∫ p, responseCross b u p) =
      (cost6 (homD b) u + cost6 (homD b) (response b u) -
      cost6 (homD b) (u-response b u))/2 := by
  have hr := response_base hb ha hu
  have hi := pair_density_integrable hb ha hu
  have hj := pair_density_integrable hb ha hr
  have hk := pair_density_integrable hb ha (base_sub hu hr)
  have he : responseCross b u = fun p =>
      ((pairD (centerOmega b 0) (pairCharge b u) +
      pairD (centerOmega b 0) (pairCharge b (response b u)) -
      pairD (centerOmega b 0) (pairCharge b (u-response b u))) p)/2 :=
    funext (response_polarization b u)
  rw [he]
  refine ⟨((hi.add hj).sub hk).div_const 2,?_⟩
  rw [integral_div,integral_sub' (hi.add hj) hk,integral_add' hi hj]
  simp only [paired_diagonal_identity hb ha]

lemma response_cross_average (b : ℝ) (u : Charge) (S x : Momentum) :
    (responseCross b u (S,x)+responseCross b u (-S,x))/2 =
    pairDiagonal (centerOmega b 0 S) x *
      ⟪pairSym b u S x,pairOut (centerOmega b 0 S) (pairSym b u S) x⟫ := by
  have he : pairSym b u S x = (1/2:ℝ) • (pairCharge b u (S,x)+pairCharge b u (-S,x)) := by
    simp only [pairSym,evenPair,halfSum,atCenter,Complex.real_smul]
    push_cast
    ring
  rw [he,real_inner_smul_left,inner_add_left]
  simp only [responseCross,center_omega_even,response_even]
  change (_*⟪_,pairResponse b u (S,x)⟫+_*⟪_,pairResponse b u (S,x)⟫)/2 =
    _*(1/2*(⟪_,pairResponse b u (S,x)⟫+⟪_,pairResponse b u (S,x)⟫))
  ring

theorem response_norm (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    cost6 (homD b) (u-response b u) =
      cost6 (homD b) u - adversePair b u - variance6 b u := by
  obtain ⟨hi,hv⟩ := response_cross_integral hb ha hu
  have hh := (paired_average_integral hi).2
  rw [Measure.volume_eq_prod] at hi
  have hj := hi.prod_right_ae
  have he : (∫ S, pairedAverage (responseCross b u) S) = adversePair b u := by
    apply integral_congr_ae
    filter_upwards [pair_sym_good hb ha hu,hj,
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hj] with S hs h₁ h₂
    rw [pairedAverage,← integral_add h₁ h₂,← integral_div]
    simp_rw [response_cross_average]
    change _ = formValue volume (pairKernel (centerOmega b 0 S)) (pairSym b u S)
    rw [pair_regular_value hs.2,(pair_action_integral hs.1 hs.2 hs.2).2]
  rw [he,hv] at hh
  unfold variance6
  linarith only [hh]

end
end Stability
