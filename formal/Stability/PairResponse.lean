import Stability.PairVariance

/-! Construction of the even pair component in the original six
momentum variables. Its weighted energy is finite on the base domain. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

theorem nonnegative_fiber {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {f : X × Y → ℝ} {g : X → ℝ} (hf : Measurable f) (hg : Integrable g)
    (h : ∀ᵐ x, (∀ᵐ y, 0 ≤ f (x,y)) ∧ Integrable (fun y => f (x,y)) ∧
      (∫ y, f (x,y)) ≤ g x) :
    Integrable f ∧ (∫ p, f p) ≤ ∫ x, g x := by
  rw [Measure.volume_eq_prod]
  have hh : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨h.mono (fun _ hx => hx.2.1),hg.mono' ?_ ?_⟩
    · exact (hf.norm.aestronglyMeasurable (μ:=volume.prod volume)).integral_prod_right'
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hx.2.2
    exact hx.1.mono fun _ hy => Real.norm_of_nonneg hy
  refine ⟨hh,?_⟩
  rw [integral_prod _ hh]
  exact integral_mono_ae hh.integral_prod_left hg (h.mono fun _ hx => hx.2.2)

def pairSym (b : ℝ) (u : Charge) (S : Momentum) := evenPair (pairCharge b u) S
def pairResponse (b : ℝ) (u : Charge) (p : Pair3) :=
  pairOut (centerOmega b 0 p.1) (pairSym b u p.1) p.2
def response (b : ℝ) (u : Charge) : Charge := pairResponse b u ∘ (pairChange b).symm
def pairResidual (b : ℝ) (u : Charge) (S : Momentum) :=
  pairVariance (centerOmega b 0 S) (pairSym b u S)
def variance6 (b : ℝ) (u : Charge) := adversePair b u - cost6 (homD b) (response b u)
def internalOmega (b : ℝ) (p : Pair3) := centerOmega b 0 (p.1+p.2)
def internalPenalty (b : ℝ) (p : Pair3) :=
  internalOmega b p * homD b p/(homD b p-internalOmega b p)

variable {b : ℝ} {u : Pair3 → ℂ}

lemma center_omega_positive (hb : 0 < b) (ha : b < 1) :
    ∀ᵐ S, 0 < centerOmega b 0 S := by
  have ht := sub_pos.mpr ha
  filter_upwards [momentum_ne_zero] with x hx
  unfold centerOmega
  positivity

lemma pair_sym_even (b : ℝ) (u : Charge) (S : Momentum) : pairSym b u (-S) = pairSym b u S := by
  funext x
  simp only [pairSym,evenPair,halfSum,neg_neg,add_comm]

lemma pair_sym_good (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    ∀ᵐ S, 0 < centerOmega b 0 S ∧ PairSlice (centerOmega b 0 S) (pairSym b u S) := by
  have hh := pair_good (center_omega_even _ _) (pair_charge_measurable b hu.meas)
    (pair_density_integrable hb ha hu)
  filter_upwards [center_omega_positive hb ha,hh] with S hS hh
  exact ⟨hS,(pair_half_slices hh.1 hh.2).1⟩

lemma response_charge (b : ℝ) (u : Charge) :
    pairCharge b (response b u) = pairResponse b u := by
  funext p
  simp only [pairCharge,response,Function.comp_apply,MeasurableEquiv.symm_apply_apply]

lemma response_even (b : ℝ) (u : Charge) (S x : Momentum) :
    pairResponse b u (-S,x) = pairResponse b u (S,x) := by
  simp only [pairResponse,center_omega_even,pair_sym_even]

lemma response_sym (b : ℝ) (u : Charge) (S : Momentum) :
    pairSym b (response b u) S = pairOut (centerOmega b 0 S) (pairSym b u S) := by
  funext x
  simp only [pairSym,evenPair,halfSum,atCenter,response_charge,response_even]
  rw [← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

lemma pair_response_meas (b : ℝ) (hu : Measurable u) : Measurable (pairResponse b u) := by
  have hm := (pairChange b).measurable
  have hw := center_omega_measurable b 0
  have hf : Measurable (fun p : Pair3 × Momentum =>
      pairKernel (centerOmega b 0 p.1.1) (p.1.2,p.2) • pairSym b u p.1.1 p.2) := by
    unfold pairKernel pairSym evenPair halfSum atCenter pairCharge Function.comp
    fun_prop
  have hi : Measurable (fun p : Pair3 => action (pairKernel (centerOmega b 0 p.1))
      (pairSym b u p.1) p.2) := hf.stronglyMeasurable.integral_prod_right'.measurable
  unfold pairResponse pairOut pairDiagonal
  exact (show Measurable (fun p : Pair3 => (√(‖p.2‖^2+2*centerOmega b 0 p.1^2))⁻¹) by fun_prop).smul hi

lemma pair_line_finite (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (pairLine (centerOmega b 0) (pairCharge b u)) :=
  (pair_line_signed (center_omega_measurable _ _) (center_omega_even _ _) zero_lt_one
    (pair_charge_measurable b hu.meas) (pair_density_integrable hb ha hu)).1

lemma response_diagonal_finite (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (pairD (centerOmega b 0) (pairResponse b u)) := by
  have hm := pair_response_meas b hu.meas
  have hw := center_omega_measurable b 0
  apply (nonnegative_fiber (by unfold pairD pairDensity pairDiagonal; fun_prop) (pair_line_finite hb ha hu) ?_).1
  filter_upwards [pair_sym_good hb ha hu] with S hS
  refine ⟨Eventually.of_forall (fun _ => ?_),(pair_outputs hS.1 hS.2).1.finite,
    sub_nonneg.mp (pair_variance_nonnegative hS.1 hS.2)⟩
  unfold pairD pairDensity pairDiagonal
  positivity

theorem response_base (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    BaseCharge b (response b u) := by
  refine ⟨(pair_response_meas b hu.meas).comp (pairChange b).symm.measurable,?_⟩
  rw [← (preserving_pair_change b).integrable_comp_emb (pairChange b).measurableEmbedding]
  apply (response_diagonal_finite hb ha hu).congr
  filter_upwards with p
  rcases p with ⟨S,x⟩
  change _ = homD b (pairChange b (S,x))*‖pairCharge b (response b u) (S,x)‖^2
  rw [response_charge,pair_change_D hb ha]
  rfl

end
end Stability
