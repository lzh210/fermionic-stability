import Stability.Dilation

/-! Reduction to a single value of the auxiliary shift and exact
dilation for a singular trial wave. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 800000

def CriticalUnit (r : ℝ) : Prop :=
  ∀ P : LabPoint, P.a/(1-P.a) = ratio r → P.μ = 1 → ChargeLower P

lemma critical_unit_iff (r : ℝ) : CriticalUnit r ↔ CriticalEstimate r := by
  refine ⟨?_,fun h P ha _ => h P ha⟩
  intro h P ha u hu
  have ht := P.shift
  let s := (√P.μ)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hq : (dilatePoint P hs).μ = 1 := by
    change s^2*P.μ = 1
    unfold s
    rw [inv_pow,Real.sq_sqrt ht.le,inv_mul_cancel₀ ht.ne']
  have hv := h (dilatePoint P hs) ha hq _ (initial_dilate hs hu)
  rw [hq,Real.sqrt_one,dilate_charge_norm hs,dilate_T P hs] at hv
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  apply le_trans _ hv
  apply le_of_eq
  unfold s
  field_simp

theorem closed_interval_from_unit {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hc : CriticalUnit r) {P : LabPoint} {ψ : Lab → ℂ} {u : Site → ℂ}
    (h₀ : 1/(ratio r) ≤ P.a/(1-P.a)) (h₁ : P.a/(1-P.a) ≤ ratio r)
    (h : Admissible P ψ u) (ν : ℝ) :
    -2500*(max 0 (-ν))^2*massNorm ψ ≤ fullForm P ν ψ u :=
  critical_full_bound hr he ((critical_unit_iff r).mp hc) h₀ h₁ h ν

def Fermionic (ψ : Wave) : Prop :=
  (∀ x, ψ (heavySwap x) = -ψ x) ∧ (∀ x, ψ (lightSwap x) = -ψ x)

lemma singular_fermionic (P : LabPoint) (u : LabCharge) : Fermionic (singularWave P u) := by
  constructor <;> intro x <;>
    simp only [singularWave,contacts_heavy,contacts_light,lab_heavy,lab_light,smul_neg]

variable {s : ℝ}

lemma dilate_contacts (hs : 0 < s) (u : LabCharge) (x : Lab) :
    contacts (dilateCharge s u) (s • x) = (s^4)⁻¹ • contacts u x := by
  simp only [contacts,dilate_heavy,dilate_light,dilate_both,dilate_site,dilate_apply hs,
    smul_sub,smul_add]

lemma dilate_singular (P : LabPoint) (hs : 0 < s) (u : LabCharge) (x : Lab) :
    singularWave (dilatePoint P hs) (dilateCharge s u) (s • x) =
      (s^6)⁻¹ • singularWave P u x := by
  rw [singularWave,dilate_contacts hs,dilate_lab_energy P hs,singularWave,smul_smul,smul_smul]
  congr 1
  ring

lemma dilate_singular_norm (P : LabPoint) (hs : 0 < s) (u : LabCharge) :
    massNorm (singularWave (dilatePoint P hs) (dilateCharge s u)) =
      massNorm (singularWave P u) := by
  let v := singularWave (dilatePoint P hs) (dilateCharge s u)
  have hh : ∀ x, ‖v (s • x)‖^2 = (s^12)⁻¹*‖singularWave P u x‖^2 := by
    intro x
    rw [show v (s • x) = _ from dilate_singular P hs u x,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (s^6)⁻¹)]
    ring
  haveI := labHaar
  unfold massNorm
  rw [integral_dilate hs (fun x => ‖singularWave P u x‖^2) (fun x => ‖v x‖^2) _ hh,
    lab_dimension]
  field_simp

lemma singular_form (P : LabPoint) (u : LabCharge) (ν : ℝ) :
    fullForm P ν (singularWave P u) u = -P.μ*massNorm (singularWave P u) +
      8*π^2*(labT P u + ν*massNorm u) := by
  simp [fullForm,fullDensity,regularPart,regularEnergy]

lemma dilate_singular_form (P : LabPoint) (hs : 0 < s) (u : LabCharge) (ν : ℝ) :
    fullForm (dilatePoint P hs) ν (singularWave (dilatePoint P hs) (dilateCharge s u))
      (dilateCharge s u) = s^2*fullForm P 0 (singularWave P u) u +
        s*(8*π^2*ν*massNorm u) := by
  rw [singular_form,singular_form,dilate_singular_norm P hs,dilate_T P hs,
    dilate_charge_norm hs]
  change -(s^2*P.μ)*_+_ = _
  ring

end
end Stability
