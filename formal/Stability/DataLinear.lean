import Stability.FermionHilbert

/-! The initial laboratory domain is a complex vector space. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

lemma singular_add (P : LabPoint) (u v : LabCharge) :
    singularWave P (u+v) = singularWave P u + singularWave P v := by
  funext x
  rw [Pi.add_apply,singularWave,singularWave,singularWave,← smul_add]
  congr 1
  simp only [contacts,Pi.add_apply]
  abel

lemma singular_smul (P : LabPoint) (a : ℂ) (u : LabCharge) :
    singularWave P (a • u) = a • singularWave P u := by
  funext x
  rw [Pi.smul_apply,singularWave,singularWave,smul_comm a]
  simp only [contacts,Pi.smul_apply,smul_add,smul_sub]

lemma singular_zero (P : LabPoint) : singularWave P 0 = 0 := by
  funext x
  simp [singularWave,contacts]

lemma regular_part_add (P : LabPoint) (φ ψ : Wave) (u v : LabCharge) :
    regularPart P (φ+ψ) (u+v) = regularPart P φ u + regularPart P ψ v := by
  rw [regularPart,regularPart,regularPart,singular_add]
  abel

lemma regular_part_smul (P : LabPoint) (a : ℂ) (φ : Wave) (u : LabCharge) :
    regularPart P (a • φ) (a • u) = a • regularPart P φ u := by
  rw [regularPart,regularPart,singular_smul,smul_sub]

lemma regular_energy_smul (P : LabPoint) (a : ℂ) (φ : Wave) :
    regularEnergy P (a • φ) = ‖a‖^2 • regularEnergy P φ := by
  funext x
  simp only [regularEnergy,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  ring

lemma regular_cost_smul (P : LabPoint) (a : ℂ) (φ : Wave) :
    regularCost P (a • φ) = ‖a‖^2*regularCost P φ := by
  simp only [regularCost,regular_energy_smul,Pi.smul_apply,smul_eq_mul,integral_const_mul]

lemma admissible_free (P : LabPoint) {φ : Lab → ℂ} (hm : Measurable φ)
    (hi : Integrable (fun x => waveWeight x*‖φ x‖^2)) : Admissible P φ 0 := by
  refine ⟨initial_zero,hm,wave_L2 hm hi,?_⟩
  rw [fullDensity,regularPart,singular_zero,sub_zero]
  exact (wave_H1_iff P hm).mp hi

lemma admissible_zero (P : LabPoint) : Admissible P 0 0 :=
  admissible_free P measurable_zero (by simp)

lemma admissible_add {P : LabPoint} {φ ψ : Wave} {u v : LabCharge}
    (h : Admissible P φ u) (k : Admissible P ψ v) : Admissible P (φ+ψ) (u+v) := by
  refine ⟨initial_add h.charge k.charge,h.measurable.add k.measurable,
    L2_add h.measurable k.measurable h.finite k.finite,?_⟩
  rw [fullDensity,regular_part_add]
  exact weighted_add (energy_measurable P) (fun x => (lab_energy_positive P x).le)
    (regular_part_measurable h) (regular_part_measurable k) h.regular k.regular

lemma admissible_smul {P : LabPoint} {φ : Wave} {u : LabCharge}
    (a : ℂ) (h : Admissible P φ u) : Admissible P (a • φ) (a • u) := by
  refine ⟨initial_cmul a h.charge,(measurable_const (a:=a)).smul h.measurable,?_,?_⟩
  · simp only [Pi.smul_apply,norm_smul,mul_pow]
    exact h.finite.const_mul _
  rw [fullDensity,regular_part_smul,regular_energy_smul]
  exact h.regular.smul _

lemma form_energy_rewrite (P : LabPoint) (ν : ℝ) (x : WaveData) :
    formEnergy P ν x = regularCost P (regularPart P x.1 x.2) +
      (controlShift ν-P.μ)*massNorm x.1 + 8*π^2*(labT P x.2 + ν*massNorm x.2) := by
  unfold formEnergy fullForm regularCost fullDensity
  ring

lemma form_energy_scale (P : LabPoint) (ν : ℝ) (a : ℂ) (x : WaveData) :
    formEnergy P ν (a • x) = ‖a‖^2*formEnergy P ν x := by
  simp only [form_energy_rewrite,Prod.smul_fst,Prod.smul_snd,regular_part_smul,
    regular_cost_smul,lab_T_cmul,mass_cmul]
  ring

end
end Stability
