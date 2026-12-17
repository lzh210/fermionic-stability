import Stability.PairGeometry
import Stability.PairSlice

/-! Upper bound on the attractive part of double exchange by a
positive quadratic form on even charges. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

def atCenter (U : Charge) (S q : Momentum) := U (S,q)
def evenPair (U : Charge) (S : Momentum) := halfSum (atCenter U S) (atCenter U (-S))
def pairLine (ω : Momentum → ℝ) (U : Charge) (S : Momentum) :=
  formValue volume (pairKernel (ω S)) (evenPair U S)
def adversePair (b : ℝ) (u : Charge) := ∫ S, pairLine (centerOmega b 0) (pairCharge b u) S
def pairSignedPrice (ω : Momentum → ℝ) (s : ℝ) (p : Pair3) := doubleShiftPrice (ω p.1) s p.2

variable {ω : Momentum → ℝ} {U : Pair3 → ℂ} {s : ℝ}

lemma pair_line_meas (hw : Measurable ω) (hu : Measurable U) : Measurable (pairLine ω U) := by
  have hi : Measurable (fun p : Momentum × Pair3 =>
      kernelForm (pairKernel (ω p.1)) (evenPair U p.1) p.2) := by
    unfold kernelForm pairKernel evenPair halfSum atCenter
    fun_prop
  exact Complex.measurable_re.comp
    (hi.stronglyMeasurable.integral_prod_right' (ν:=volume.prod volume)).measurable

lemma pair_line_nonneg (ω : Momentum → ℝ) (hu : Measurable U) (S : Momentum) :
    0 ≤ pairLine ω U S := by
  apply pair_gram
  unfold evenPair halfSum atCenter
  fun_prop

lemma pair_good (he : ∀ S, ω (-S) = ω S) (hu : Measurable U) (hi : Integrable (pairD ω U)) :
    ∀ᵐ S, PairSlice (ω S) (atCenter U S) ∧ PairSlice (ω S) (atCenter U (-S)) := by
  rw [Measure.volume_eq_prod] at hi
  have h := hi.prod_right_ae
  filter_upwards [h,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h] with S h₁ h₂
  have hm (T : Momentum) : Measurable (atCenter U T) := by unfold atCenter; fun_prop
  simp only [pairD,he] at h₂
  exact ⟨⟨hm S,h₁⟩,hm _,h₂⟩

lemma pair_signed_integrable (hw : Measurable ω) (hs : 0 < s) (hu : Measurable U)
    (hi : Integrable (pairD ω U)) :
    Integrable (fun p => pairSignedPrice ω s p * ‖U p‖^2) := by
  change Integrable (fun p => pairDiagonal (ω p.1) p.2 * ‖U p‖^2) at hi
  unfold pairSignedPrice doubleShiftPrice
  refine signed_price_integrable (X:=Pair3) (u:=U) hs (a:=fun q => ‖q.2‖)
    (d:=fun q => pairDiagonal (ω q.1) q.2) (by fun_prop) (by unfold pairDiagonal; fun_prop) ?_ hu hi
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae momentum_ne_zero] with p hp
  exact ⟨norm_pos_iff.mpr hp,pair_diag_norm _ _⟩

lemma pair_slice_signed (hs : 0 < s) {d : ℝ} {u v : Momentum → ℂ}
    (hu : PairSlice d u) (hv : PairSlice d v) :
    formValue volume (pairKernel d) (halfSum u v) ≤
      ((∫ x, doubleShiftPrice d s x * ‖u x‖^2)+(∫ x, doubleShiftPrice d s x * ‖v x‖^2))/2 := by
  have he := (pair_half_slices hu hv).1
  have hh := double_signed_bound hs he.meas he.finite
  apply hh.2.2.trans
  have hi := (double_signed_bound hs hu.meas hu.finite).1
  have hj := (double_signed_bound hs hv.meas hv.finite).1
  rw [← integral_add hi hj,← integral_div]
  apply integral_mono_ae hh.1 ((hi.add hj).div_const 2)
  filter_upwards [momentum_ne_zero] with x hx
  have hn : 0 ≤ doubleShiftPrice d s x :=
    (signed_price_range hs (norm_pos_iff.mpr hx) (pair_diag_norm _ _)).1
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (half_sum_square u v x)) hn]

theorem pair_line_signed (hw : Measurable ω) (he : ∀ S, ω (-S) = ω S)
    (hs : 0 < s) (hu : Measurable U) (hi : Integrable (pairD ω U)) :
    Integrable (pairLine ω U) ∧ (∫ S, pairLine ω U S) ≤ cost6 (pairSignedPrice ω s) U := by
  obtain ⟨hj,hv⟩ := paired_average_integral (pair_signed_integrable hw hs hu hi)
  have h : ∀ᵐ S, ‖pairLine ω U S‖ ≤ pairedAverage
      (fun p => pairSignedPrice ω s p * ‖U p‖^2) S := by
    filter_upwards [pair_good he hu hi] with S hS
    rw [Real.norm_eq_abs,abs_of_nonneg (pair_line_nonneg ω hu S)]
    simp only [pairedAverage,pairSignedPrice,he]
    exact pair_slice_signed hs hS.1 hS.2
  have hk := hj.mono' (pair_line_meas hw hu).aestronglyMeasurable h
  exact ⟨hk,(integral_mono_ae hk hj (h.mono fun _ hS => (le_abs_self _).trans hS)).trans_eq hv⟩

end
end Stability
