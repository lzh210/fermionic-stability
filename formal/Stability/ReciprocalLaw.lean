import Stability.Kelvin
import Stability.ShiftIntegrals
import Stability.Weight
import Stability.Directional

/-! Probability laws invariant under Kelvin inversion. A single second
moment controls the signed deficit for both exchange channels. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

def radiusMoment (P : Momentum → ℝ) := ∫ z, P z*qRad ‖z‖

structure ReciprocalLaw (P : Momentum → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ P z
  mass : (∫ z, P z) = 1
  symmetry : ∀ z, z ≠ 0 → P (kelvin z) = ‖z‖^6 * P z
  moment : radiusMoment P ∈ Icc (3/40:ℝ) (7/25)

def spectralWeight (a s : ℝ) := weight (a/|s|)

lemma spectral_row_weight {a : ℝ} (ha : 0 ≤ a) : RowWeight (spectralWeight a) := by
  refine ⟨by unfold spectralWeight weight; fun_prop,fun _ => weight_pos (by positivity),?_⟩
  intro t
  exact (weight_antitone le_rfl (by positivity : 0 ≤ a/|t|)).trans (by norm_num [weight])

lemma probability_factor {P : Momentum → ℝ} (hi : Integrable P)
    (hn : ∀ z, 0 ≤ P z) {w : Momentum → ℝ}
    (hm : Measurable w) (hb : ∀ z, w z ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => P z*w z) := by
  apply hi.mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (hb z).1)]
  exact mul_le_of_le_one_right (hn _) (hb _).2

lemma reciprocal_deficit {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    (weight (x/s) + weight (x/s⁻¹))/2 ≤ weight x * (1-slope x*qRad s) := by
  let r := (s-1)/(s+1)
  have hr₁ : -1 < r := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hr₂ : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ : (1+r)/(1-r) = s := by
    rw [div_eq_iff (by linarith : 1-r ≠ 0)]
    unfold r
    field_simp
    ring
  have h₂ : (1-r)/(1+r) = 1/s := by
    rw [div_eq_div_iff (by linarith) hs.ne']
    unfold r
    field_simp
    ring
  have h := weight_pair_lower hx hr₁ hr₂
  rw [h₁,h₂,← mul_div_assoc,mul_one] at h
  have hp := weight_pos hx.le
  have hh := (div_le_iff₀ (show 0 < 2*weight x by positivity)).mp
    (show (weight (x*s)+weight (x/s))/(2*weight x) ≤ 1-slope x*r^2 by linarith)
  rw [div_inv_eq_mul]
  change _ ≤ weight x*(1-slope x*r^2)
  linarith

theorem reciprocal_bound {P : Momentum → ℝ} (h : ReciprocalLaw P) {x : ℝ}
    (hx : 0 < x) :
    (∫ z, P z * weight (x/‖z‖)) ≤ weight x * (1-signedBound x) := by
  have hi := positive_integral_integrable (show 0 < ∫ z, P z by rw [h.mass]; norm_num)
  have hI := probability_factor hi h.nonneg (w:=fun z => qRad ‖z‖)
    (by unfold qRad; fun_prop) (fun z => q_rad_range (norm_nonneg _))
  have hb (t : ℝ) (ht : 0 ≤ t) : weight (x/t) ∈ Icc (0:ℝ) 1 :=
    ⟨(weight_pos (by positivity)).le,(weight_antitone le_rfl (by positivity : 0 ≤ x/t)).trans
      (by norm_num [weight])⟩
  have h₁ := probability_factor hi h.nonneg (w:=fun z => weight (x/‖z‖))
    (by unfold weight; fun_prop) (fun z => hb _ (norm_nonneg _))
  have h₂ := probability_factor hi h.nonneg (w:=fun z => weight (x/‖z‖⁻¹))
    (by unfold weight; fun_prop) (fun z => hb _ (by positivity))
  have he := kelvin_pairing h.symmetry (fun s => weight (x/s))
  have hv : (∫ z, (P z*weight (x/‖z‖)+P z*weight (x/‖z‖⁻¹))/2) ≤
      ∫ z, weight x*(P z-slope x*(P z*qRad ‖z‖)) := by
    apply integral_mono_ae ((h₁.add h₂).div_const _) ((hi.sub (hI.const_mul _)).const_mul _)
    filter_upwards [momentum_ne_zero] with z hz
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left (reciprocal_deficit hx (norm_pos_iff.mpr hz))
      (h.nonneg z)]
  rw [integral_div,integral_add h₁ h₂,← he,integral_const_mul,
    integral_sub hi (hI.const_mul _),integral_const_mul,h.mass] at hv
  have hm := mul_le_mul_of_nonneg_left
    (moment_lower hx h.moment.1 h.moment.2) (weight_pos hx.le).le
  unfold radiusMoment at hm
  linarith only [hm,hv]

end
end Stability
