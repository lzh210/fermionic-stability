import Stability.Singular

/-! Independence of the regular-plus-singular decomposition from
the auxiliary shift, including equality of the values of the forms. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 900000

def regularPart (P : LabPoint) (ψ : Wave) (u : LabCharge) :=
  ψ - singularWave P u

def fullDensity (P : LabPoint) (ψ : Wave) (u : LabCharge) :=
  regularEnergy P (regularPart P ψ u)

def fullForm (P : LabPoint) (ν : ℝ) (ψ : Wave) (u : LabCharge) :=
  (∫ x, fullDensity P ψ u x) - P.μ*massNorm ψ +
    8*π^2*(labT P u + ν*massNorm u)

structure Admissible (P : LabPoint) (ψ : Lab → ℂ) (u : Site → ℂ) : Prop where
  charge : Initial u
  measurable : Measurable ψ
  finite : Integrable (fun x => ‖ψ x‖^2)
  regular : Integrable (fullDensity P ψ u)

lemma singular_admissible (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Admissible P (singularWave P u) u := by
  refine ⟨hu,singular_measurable P hu.measurable,
    (singular_bounded P hu.measurable (initial_L2 hu)).1,?_⟩
  unfold fullDensity regularEnergy regularPart
  simp

lemma regular_expansion {e : ℝ} (he : 0 < e) (f z : ℂ) :
    e*‖f - (1/e : ℝ) • z‖^2 =
      e*‖f‖^2 - 2*(f*conj z).re + 1/e*‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/e)]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]
  field_simp
  ring

lemma regular_shift_identity {P R : LabPoint} (ha : R.a = P.a) (ψ : Wave)
    (u : LabCharge) (x : Lab) :
    fullDensity R ψ u x = fullDensity P ψ u x + (R.μ-P.μ)*‖ψ x‖^2 -
      (1/labEnergy P x - 1/labEnergy R x)*‖contacts u x‖^2 := by
  simp only [fullDensity,regularEnergy,regularPart,Pi.sub_apply,singularWave,
    regular_expansion (lab_energy_positive _ _)]
  have he : labEnergy R x = labEnergy P x + (R.μ-P.μ) := by unfold labEnergy; rw [ha]; ring
  rw [he]
  ring

theorem lab_shift_arbitrary {P R : LabPoint} (ha : R.a = P.a)
    {u : Site → ℂ} (hu : Initial u) :
    Integrable (fun x => (1/labEnergy P x - 1/labEnergy R x)*‖contacts u x‖^2) ∧
    (∫ x, (1/labEnergy P x - 1/labEnergy R x)*‖contacts u x‖^2) =
      8*π^2*(labT R u - labT P u) := by
  rcases le_total P.μ R.μ with h|h
  · exact laboratory_shift ha h hu
  obtain ⟨hi,hv⟩ := laboratory_shift ha.symm h hu
  have he : (fun x => (1/labEnergy P x - 1/labEnergy R x)*‖contacts u x‖^2) =
      fun x => -((1/labEnergy R x - 1/labEnergy P x)*‖contacts u x‖^2) := by
    funext x; ring
  rw [he]
  refine ⟨hi.neg,?_⟩
  rw [integral_neg,hv]
  ring

theorem full_shift {P R : LabPoint} (ha : R.a = P.a) {ψ : Lab → ℂ} {u : Site → ℂ}
    (h : Admissible P ψ u) (ν : ℝ) :
    Admissible R ψ u ∧ fullForm R ν ψ u = fullForm P ν ψ u := by
  obtain ⟨hi,hv⟩ := lab_shift_arbitrary ha h.charge
  have hd : fullDensity R ψ u = fun x => fullDensity P ψ u x +
      (R.μ-P.μ)*‖ψ x‖^2 - (1/labEnergy P x - 1/labEnergy R x)*‖contacts u x‖^2 :=
    funext (regular_shift_identity ha ψ u)
  have hj := h.finite.const_mul (R.μ-P.μ)
  have hk : Integrable (fun x => fullDensity P ψ u x + (R.μ-P.μ)*‖ψ x‖^2) :=
    h.regular.add hj
  refine ⟨⟨h.charge,h.measurable,h.finite,by rw [hd]; exact hk.sub hi⟩,?_⟩
  unfold fullForm
  rw [hd,integral_sub hk hi,integral_add h.regular hj,integral_const_mul,hv]
  unfold massNorm
  ring

end
end Stability
