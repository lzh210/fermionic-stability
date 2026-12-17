import Stability.SingleShift

/-! Normalizing a negative charge direction to a unit-norm singular wave. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

lemma site_ae_zero {u : Site → ℂ} (hu : u =ᵐ[volume] 0) :
    ∀ᵐ x : Lab, u (site x) = 0 := by
  have hi : ∀ᵐ z : Site × Momentum, u z.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hu
  have hp := (preserving_lab_map.symm _).quasiMeasurePreserving
  exact hp.ae hi

lemma lab_T_ae_zero (P : LabPoint) {u : Site → ℂ} (hu : u =ᵐ[volume] 0) :
    labT P u = 0 := by
  have hd : labDiag P u =ᵐ[volume] 0 := by
    filter_upwards [hu] with q hq
    simp [labDiag,hq]
  have he : labCross P u =ᵐ[volume] 0 := by
    filter_upwards [site_ae_zero hu] with x hx
    simp [labCross,hx]
  rw [labT,integral_congr_ae hd,integral_congr_ae he]
  simp

lemma mass_norm_nonneg {X : Type*} [MeasureSpace X] (f : X → ℂ) : 0 ≤ massNorm f :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma mass_norm_zero {X : Type*} [MeasureSpace X] {f : X → ℂ}
    (hi : Integrable (fun x => ‖f x‖^2)) (hz : massNorm f = 0) : f =ᵐ[volume] 0 := by
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (‖f x‖)) hi).mp hz
  filter_upwards [h] with x hx
  simpa using hx

lemma singular_ae_zero {P : LabPoint} {u : Site → ℂ} (hu : Initial u)
    (h : massNorm (singularWave P u) = 0) : u =ᵐ[volume] 0 := by
  have hh := mass_norm_zero (singular_admissible P hu).finite h
  apply singular_unique (P:=P) (initial_L2 hu)
  apply (integrable_zero Lab ℝ volume).congr
  filter_upwards [hh] with x hx
  simp [regularEnergy,hx]

lemma negative_singular_positive {P : LabPoint} {u : Site → ℂ}
    (hu : Initial u) (hn : labT P u < 0) : 0 < massNorm (singularWave P u) := by
  refine (mass_norm_nonneg _).lt_of_ne fun he => hn.ne ?_
  exact lab_T_ae_zero P (singular_ae_zero hu he.symm)

def amplitude (c : ℝ) (u : LabCharge) (q : Site) := c • u q

lemma amplitude_sq (c : ℝ) (z : ℂ) : ‖c • z‖^2 = c^2*‖z‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

lemma amplitude_initial (c : ℝ) {u : Site → ℂ} (hu : Initial u) :
    Initial (amplitude c u) := by
  have hm := hu.measurable
  refine ⟨by unfold amplitude; fun_prop,?_⟩
  apply (hu.finite.const_mul (c^2)).congr
  filter_upwards with q
  rw [amplitude,amplitude_sq]
  ring

lemma amplitude_mass (c : ℝ) (u : LabCharge) :
    massNorm (amplitude c u) = c^2 * massNorm u := by
  simp only [massNorm,amplitude,amplitude_sq,integral_const_mul]

lemma amplitude_singular (P : LabPoint) (c : ℝ) (u : LabCharge) (x : Lab) :
    singularWave P (amplitude c u) x = c • singularWave P u x := by
  have he : contacts (amplitude c u) x = c • contacts u x := by
    simp only [contacts,amplitude,smul_add,smul_sub]
  rw [singularWave,singularWave,he,smul_comm]

lemma amplitude_singular_norm (P : LabPoint) (c : ℝ) (u : LabCharge) :
    massNorm (singularWave P (amplitude c u)) = c^2 * massNorm (singularWave P u) := by
  simp only [massNorm,amplitude_singular,amplitude_sq,integral_const_mul]

lemma amplitude_T (P : LabPoint) (c : ℝ) (u : LabCharge) :
    labT P (amplitude c u) = c^2 * labT P u := by
  have hd (q : Site) : labDiag P (amplitude c u) q = c^2*labDiag P u q := by
    rw [labDiag,labDiag,amplitude,amplitude_sq]
    ring
  have he (x : Lab) : labCross P (amplitude c u) x = c^2*labCross P u x := by
    simp only [labCross,amplitude,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,
      Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  simp only [labT,hd,he,integral_const_mul]
  ring

theorem normalize_negative {P : LabPoint} {u : Site → ℂ} (hu : Initial u)
    (hn : labT P u < 0) :
    ∃ v : Site → ℂ, Initial v ∧ labT P v < 0 ∧ massNorm (singularWave P v) = 1 := by
  have hp := negative_singular_positive hu hn
  let c := (√(massNorm (singularWave P u)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨amplitude c u,amplitude_initial c hu,?_,?_⟩
  · rw [amplitude_T]
    exact mul_neg_of_pos_of_neg (by positivity) hn
  rw [amplitude_singular_norm]
  unfold c
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

end
end Stability
