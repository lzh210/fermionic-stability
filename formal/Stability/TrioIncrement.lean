import Stability.TrioResolvent

/-! Exact resolvent identity for the trimer charge, including zero
initial shift. The estimate on the increment holds on either side of
the mass threshold. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {a m n : ℝ} {u : Momentum → ℂ}

lemma trio_row_increment (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hn : 0 < n)
    (hu : TrioInitial u) :
    (n-m)*singleCost (trioRow a m n) u =
      2*π^2*(singleCost (singleD a n) u-singleCost (singleD a m) u) := by
  unfold singleCost
  rw [← integral_sub (trio_diag_integrable ha hb hn.le hu) (trio_diag_integrable ha hb hm hu),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hx : 0 < singleD a m x+singleD a n x :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) ((sqrt_pos.mpr hn).trans_le (trio_D_lower ha hb n x))
  have he : n-m = (singleD a n x-singleD a m x)*(singleD a m x+singleD a n x) := by
    linarith only [trio_D_sq ha hb hm x,trio_D_sq ha hb hn.le x]
  rw [trioRow,he]
  field_simp

lemma trio_energy_ae (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) :
    ∀ᵐ p, 0 < trioEnergy a m p := by
  have h : ∀ᵐ p : Pair3, p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero
  filter_upwards [h] with p hp
  have ht := sub_pos.mpr hb
  exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) (trimer_kinetic_lower ha _ _)) hm

lemma physical_single_formula (a m : ℝ) (p : Pair3) :
    physicalSingle a m p = 1/(2*π^2*trioEnergy a m p) := by
  simp only [physicalSingle,singleKernel,singleSquare,trioEnergy,trimerKinetic,norm_neg,
    inner_neg_right,mul_neg,sub_neg_eq_add]

lemma trio_exchange_increment (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hn : 0 < n)
    (hu : SingleDomain u) :
    (n-m)*(∫ p, mixedPair (trioKernel a m n) u u p) =
      2*π^2*(physicalValue a m u-physicalValue a n u) := by
  obtain ⟨hi,hv⟩ := form_mixed (physical_absolute ha hb hm hu)
  obtain ⟨hj,hv'⟩ := form_mixed (physical_absolute ha hb hn.le hu)
  rw [physicalValue,physicalValue,hv,hv',← integral_sub hi hj,← Measure.volume_eq_prod,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [trio_energy_ae ha hb hm,trio_energy_ae ha hb hn.le] with p hp hq
  have he : n-m = trioEnergy a n p - trioEnergy a m p := by unfold trioEnergy; ring
  simp only [mixedPair,trioKernel,physical_single_formula]
  rw [he]
  field_simp

theorem trio_charge_increment (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hn : 0 < n)
    (hu : TrioInitial u) :
    (n-m)*(∫ p, trioGap a m n u p) = 4*π^2*(trioT a n u - trioT a m u) := by
  obtain ⟨hd,hi⟩ := trio_initial_iff.mp hu
  rw [(trio_gap_identity ha hb hm hn hu.1 hi).2.1,trioT,trioT]
  linarith only [trio_row_increment ha hb hm hn hu,trio_exchange_increment ha hb hm hn hd]

theorem trio_increment_bound (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hn : 0 < n)
    (hmn : m ≤ n) (hu : TrioInitial u) :
    0 ≤ trioT a n u - trioT a m u ∧
    trioT a n u - trioT a m u ≤ 2*(√n-√m)*massNorm u := by
  have hi := (trio_initial_iff.mp hu).2
  have hp : 0 < 4*π^2 := by positivity
  have he := trio_charge_increment ha hb hm hn hu
  have hk : 0 ≤ ∫ p, trioGap a m n u p :=
    integral_nonneg fun p => mul_nonneg (trio_kernel_nonneg ha hb hm hn p) (sq_nonneg _)
  refine ⟨nonneg_of_mul_nonneg_right (he ▸ mul_nonneg (sub_nonneg.mpr hmn) hk) hp,?_⟩
  have h := (trio_gap_identity ha hb hm hn hu.1 hi).2.2.trans
    (mul_le_mul_of_nonneg_left (trio_row_bounds ha hb m hn hu.1 hi).2 (by norm_num))
  apply le_of_mul_le_mul_left _ hp
  rw [← he]
  refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hmn)).trans_eq ?_
  have hq : 0 < √m+√n := by positivity
  have hv : n-m = (√n-√m)*(√m+√n) := by linarith [sq_sqrt hm,sq_sqrt hn.le]
  rw [hv]
  field_simp

theorem trio_zero_limit (ha : 0 < a) (hb : a < 1) (hn : 0 < n) (hu : TrioInitial u) :
    trioT a n u ≤ bareCost a u + physicalValue a 0 u + 2*√n*massNorm u := by
  have hh := (trio_increment_bound ha hb le_rfl hn hn.le hu).2
  rw [sqrt_zero,sub_zero,sub_le_iff_le_add,add_comm] at hh
  simpa only [trioT,bareCost,funext (trio_D_zero ha hb),bareD] using hh

end
end Stability

