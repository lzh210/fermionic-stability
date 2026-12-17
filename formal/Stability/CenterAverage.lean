import Stability.PointEvaluation

/-! Cancellation between opposite pair centers in a single exchange.
Only the variance density of the input charge remains in the bound. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 630000

def complementQ (c : ℝ) (k S : Momentum) := k-(1-c) • S
def exchangeLink (c : ℝ) (p : Pair3) (S : Momentum) :=
  oddExchange c p.1 (p.2,S-p.1)
def linkTerm (c : ℝ) (f : Charge) (p : Pair3) (S : Momentum) :=
  exchangeLink c p S • response c f (p.1,S-p.1)
def linkAverage (c : ℝ) (f : Charge) (p : Pair3) (S : Momentum) :=
  (1/2:ℝ) • (linkTerm c f p S+linkTerm c f p (-S))
def intensity (c : ℝ) (p : Pair3) (S : Momentum) :=
  outGram (centerOmega c 0 S) (exchangeLink c p S/2) (exchangeLink c p (-S)/2)
    (complementQ c p.1 S) (complementQ c p.1 (-S))

lemma intensity_meas (c : ℝ) :
    Measurable (fun q : Momentum × Pair3 => intensity c q.2 q.1) := by
  have hw := center_omega_measurable c 0
  unfold intensity outGram twoGram outKernel evalKernel columnKernel pairKernel
    pairDiagonal complementQ exchangeLink oddExchange exchangeKernel reflected lightShift kinetic
  fun_prop

lemma link_average_meas (c : ℝ) {u : Pair3 → ℂ} (hu : Measurable u) (p : Pair3) :
    Measurable (linkAverage c u p) := by
  have hm := pair_response_meas c hu
  have hh := (pairChange c).symm.measurable
  unfold linkAverage linkTerm response Function.comp exchangeLink oddExchange
    exchangeKernel reflected lightShift kinetic
  fun_prop

lemma link_integral (c : ℝ) (f : Charge) (p : Pair3) :
    channelAction c (response c f) p = ∫ S, linkTerm c f p S := by
  exact (integral_sub_right_eq_self (fun t => oddExchange c p.1 (p.2,t) •
    response c f (p.1,t)) p.1 (μ:=volume)).symm

lemma link_average_norm (c : ℝ) (f : Charge) (p : Pair3) :
    ‖channelAction c (response c f) p‖ ≤ ‖∫ S, linkAverage c f p S‖ := by
  rw [link_integral]
  by_cases hi : Integrable (linkTerm c f p)
  · unfold linkAverage
    rw [integral_smul,integral_add hi hi.comp_neg,integral_neg_eq_self (linkTerm c f p) volume,
      ← two_smul ℝ,smul_smul]
    norm_num
  rw [integral_undef hi,norm_zero]
  exact norm_nonneg _

lemma link_response (c : ℝ) (f : Charge) (k S : Momentum) :
    response c f (k,S-k) = pairOut (centerOmega c 0 S) (pairSym c f S)
      (complementQ c k S) := by
  have h : (pairChange c).symm (k,S-k) = (S,complementQ c k S) := by
    rw [pair_change_symm,complementQ]
    congr 1 <;> module
  rw [response,Function.comp_apply,h]
  rfl

lemma link_average_pair (c : ℝ) (f : Charge) (p : Pair3) (S : Momentum) :
    linkAverage c f p S =
    (exchangeLink c p S/2) • pairOut (centerOmega c 0 S) (pairSym c f S) (complementQ c p.1 S) +
    (exchangeLink c p (-S)/2) • pairOut (centerOmega c 0 S) (pairSym c f S)
      (complementQ c p.1 (-S)) := by
  rw [linkAverage,linkTerm,linkTerm,link_response,link_response,center_omega_even,pair_sym_even]
  module

variable {c : ℝ} {f : Pair3 → ℂ}

theorem intensity_estimate (hc : 0 < c) (hc' : c < 1) (hf : BaseCharge c f) (p : Pair3) :
    ∀ᵐ S, 0 ≤ intensity c p S ∧
      ‖linkAverage c f p S‖^2 ≤ intensity c p S*pairResidual c f S := by
  filter_upwards [pair_sym_good hc hc' hf] with S hs
  rw [link_average_pair]
  exact out_evaluation hs.1 hs.2 _ _ _ _

lemma intensity_nonneg (hc : 0 < c) (hc' : c < 1) {S : Momentum} (hS : S ≠ 0) (p : Pair3) :
    0 ≤ intensity c p S := by
  have hp : 0 < centerOmega c 0 S := by
    have := sub_pos.mpr hc'
    unfold centerOmega; positivity
  have hz : PairSlice (centerOmega c 0 S) (fun _ => 0) := by
    refine ⟨measurable_const,?_⟩
    have he : pairDensity (centerOmega c 0 S) (fun _ => 0) = fun _ => 0 := by
      funext x; simp [pairDensity]
    rw [he]
    exact integrable_zero _ _ _
  exact (out_evaluation hp hz (exchangeLink c p S/2) (exchangeLink c p (-S)/2)
    (complementQ c p.1 S) (complementQ c p.1 (-S))).1

end
end Stability
