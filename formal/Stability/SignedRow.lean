import Stability.HeavyMoment
import Stability.DoubleMoment

/-! The common shift multiplier for a probability row. Here A is
the homogeneous diagonal and D includes the other momentum. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 620000

def lawAverage (P : Momentum → ℝ) (x : ℝ) := ∫ z, P z * weight (x/‖z‖)
def lawRow (P : Momentum → ℝ) (s A : ℝ) := A * lawAverage P (s/A) / weight (s/A)
def signedPrice (s A D : ℝ) := D*(1-(signedBound (s/D)+3/4*(1-A/D)))

variable {P : Momentum → ℝ} {s A D : ℝ}

lemma law_average_integrable (h : ReciprocalLaw P) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun z => P z * weight (x/‖z‖)) := by
  have hi := positive_integral_integrable (show 0 < ∫ z, P z by rw [h.mass]; norm_num)
  apply probability_factor hi h.nonneg (w:=fun z => weight (x/‖z‖))
  · unfold weight; fun_prop
  intro z
  refine ⟨(weight_pos (by positivity)).le,?_⟩
  exact (weight_antitone le_rfl (by positivity : 0 ≤ x/‖z‖)).trans (by norm_num [weight])

lemma law_average_order (h : ReciprocalLaw P) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    lawAverage P y ≤ lawAverage P x := by
  apply integral_mono (law_average_integrable h (hx.trans hy)) (law_average_integrable h hx)
  intro z
  exact mul_le_mul_of_nonneg_left (weight_antitone (by positivity)
    (div_le_div_of_nonneg_right hy (norm_nonneg _))) (h.nonneg z)

theorem signed_law_bound (h : ReciprocalLaw P) (hs : 0 < s) (ha : 0 < A) (hd : A ≤ D) :
    lawRow P s A ≤ signedPrice s A D := by
  have hD := ha.trans_le hd
  have hx : 0 < s/D := by positivity
  have hz : 0 < A/D := by positivity
  have hi := weight_pos (show 0 ≤ s/A by positivity)
  have hh := signed_multiplier hx hz ((div_le_one hD).mpr hd) (le_refl (signedBound (s/D)))
  rw [show s/D/(A/D) = s/A by field_simp] at hh
  have hv := (law_average_order h hx.le (div_le_div_of_nonneg_left hs.le ha hd)).trans
    (reciprocal_bound h hx)
  rw [lawRow,signedPrice]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv ha.le) hi.le).trans ?_
  have ht := mul_le_mul_of_nonneg_left hh hD.le
  field_simp at ht ⊢
  linarith only [ht]

lemma signed_price_range (hs : 0 < s) (ha : 0 < A) (hd : A ≤ D) :
    0 ≤ signedPrice s A D ∧ signedPrice s A D ≤ 2*D := by
  have hp := ha.trans_le hd
  obtain ⟨hl,hu⟩ := signed_range (show 0 < s/D by positivity)
  have hx : 0 < A/D := by positivity
  have hx' := (div_le_one hp).mpr hd
  unfold signedPrice
  constructor
  · exact mul_nonneg hp.le (by linarith)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

lemma signed_price_measurable {X : Type*} [MeasurableSpace X] {a d : X → ℝ} (s : ℝ)
    (ha : Measurable a) (hd : Measurable d) :
    Measurable (fun x => signedPrice s (a x) (d x)) := by
  have hb : Measurable signedBound := by
    unfold signedBound
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  unfold signedPrice
  fun_prop

lemma signed_price_integrable {X : Type*} [MeasureSpace X] {a d : X → ℝ}
    (hs : 0 < s) (ha : Measurable a) (hd : Measurable d) (hp : ∀ᵐ x, 0 < a x ∧ a x ≤ d x)
    {u : X → ℂ} (hu : Measurable u) (hi : Integrable (fun x => d x*‖u x‖^2)) :
    Integrable (fun x => signedPrice s (a x) (d x)*‖u x‖^2) := by
  apply (hi.const_mul (2:ℝ)).mono'
    ((signed_price_measurable _ ha hd).mul (hu.norm.pow_const _)).aestronglyMeasurable
  filter_upwards [hp] with x hx
  obtain ⟨hl,hr⟩ := signed_price_range hs hx.1 hx.2
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg hl (sq_nonneg _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end
end Stability
