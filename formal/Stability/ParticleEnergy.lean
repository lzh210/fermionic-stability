import Stability.Vanishing

/-! A fixed shift of the particle form, large enough to control the regular
energy, the charge form, and the two unweighted L² norms simultaneously. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

abbrev WaveData := Wave × LabCharge

def controlShift (ν : ℝ) := (100*(|ν|+1))^2
def formEnergy (P : LabPoint) (ν : ℝ) (x : WaveData) :=
  fullForm P ν x.1 x.2 + controlShift ν * massNorm x.1

def controlPoint (P : LabPoint) (ν : ℝ) := withShift P (controlShift ν)
  (by unfold controlShift; positivity)

lemma shift_large (ν : ℝ) : 1 ≤ -2500*(max 0 (-ν))^2 + controlShift ν := by
  have hh : max 0 (-ν) ≤ |ν| := max_le (abs_nonneg ν) (neg_le_abs ν)
  unfold controlShift
  linarith only [abs_nonneg ν,sq_nonneg |ν|,pow_le_pow_left₀ (le_max_left 0 _) hh 2]

lemma form_energy_mass {P : LabPoint} {ν : ℝ} (h : Stable P ν)
    {x : WaveData} (hf : AEFermionic x.1) (ha : Admissible P x.1 x.2) :
    massNorm x.1 ≤ formEnergy P ν x := by
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  have hk := sharp_threshold hα P ν
  have hl := bound_at_ae (hk.2.1 (hk.1.mp h)) hf ha
  unfold formEnergy
  linarith only [hl,mul_le_mul_of_nonneg_right (shift_large ν) (mass_norm_nonneg x.1)]

lemma control_charge_lower {P : LabPoint} {ν : ℝ} (h : Stable P ν) :
    ChargeLower (controlPoint P ν) := by
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  exact sharp_charge hα ((sharp_threshold hα P ν).1.mp h)

lemma form_energy_shift {P R : LabPoint} {ν : ℝ} (ha : R.a = P.a)
    {x : WaveData} (h : Admissible P x.1 x.2) : formEnergy R ν x = formEnergy P ν x := by
  rw [formEnergy,formEnergy,(full_shift ha h ν).2]

lemma form_energy_eq {P : LabPoint} (ν : ℝ) {x : WaveData} (h : Admissible P x.1 x.2) :
    formEnergy P ν x = regularCost (controlPoint P ν)
      (regularPart (controlPoint P ν) x.1 x.2) +
      8*π^2*(labT (controlPoint P ν) x.2 + ν*massNorm x.2) := by
  rw [← form_energy_shift (P:=P) (R:=controlPoint P ν) (x:=x) rfl h,formEnergy,fullForm,
    show (controlPoint P ν).μ = controlShift ν from rfl,fullDensity,regularCost]
  ring

lemma control_admissible {P : LabPoint} (ν : ℝ) {φ : Wave} {u : LabCharge}
    (h : Admissible P φ u) : Admissible (controlPoint P ν) φ u :=
  (full_shift (P:=P) (R:=controlPoint P ν) rfl h ν).1

lemma form_energy_controls {P : LabPoint} {ν : ℝ} (h : Stable P ν)
    {x : WaveData} (ha : Admissible P x.1 x.2) :
    regularCost (controlPoint P ν) (regularPart (controlPoint P ν) x.1 x.2) ≤ formEnergy P ν x ∧
    4*π^2*labT (controlPoint P ν) x.2 ≤ formEnergy P ν x ∧
    8*π^2*massNorm x.2 ≤ formEnergy P ν x := by
  have hc := control_charge_lower h x.2 ha.charge
  rw [show (controlPoint P ν).μ = (100*(|ν|+1))^2 from rfl,Real.sqrt_sq (by positivity)] at hc
  have hs := mass_norm_nonneg x.2
  have hh : labT (controlPoint P ν) x.2 / 2 + massNorm x.2 ≤
      labT (controlPoint P ν) x.2 + ν*massNorm x.2 := by
    linarith only [hc,mul_le_mul_of_nonneg_right (neg_le_abs ν) hs]
  have hp := charge_lower_nonneg (control_charge_lower h) ha.charge
  have hr := regular_nonneg (controlPoint P ν) (regularPart (controlPoint P ν) x.1 x.2)
  have hl := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*π^2)
  rw [form_energy_eq ν (x:=x) ha]
  have h₁ : 0 ≤ 8*π^2*massNorm x.2 := by positivity
  have h₂ : 0 ≤ 4*π^2*labT (controlPoint P ν) x.2 := by positivity
  exact ⟨by linarith only [hl,h₁,h₂],by linarith only [hr,hl,h₁],by linarith only [hr,hl,h₂]⟩

lemma admissible_sub {P : LabPoint} {φ ψ : Wave} {u v : LabCharge}
    (h : Admissible P φ u) (k : Admissible P ψ v) : Admissible P (φ-ψ) (u-v) := by
  refine ⟨initial_sub h.charge k.charge,h.measurable.sub k.measurable,
    L2_sub h.measurable k.measurable h.finite k.finite,?_⟩
  rw [fullDensity,regular_part_sub]
  exact regular_sub_integrable P (regular_part_measurable h) (regular_part_measurable k)
    h.regular k.regular

end
end Stability
