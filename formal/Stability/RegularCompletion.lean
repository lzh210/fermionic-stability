import Stability.MassCompletion

/-! Completeness of the weighted regular energy and its injection into
the unweighted particle Hilbert space, proved in Fourier coordinates. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 630000

def regularCost (P : LabPoint) (φ : Wave) := ∫ x, regularEnergy P φ x

def weightedWave (P : LabPoint) (φ : Wave) (x : Lab) := √(labEnergy P x) • φ x

lemma energy_measurable (P : LabPoint) : Measurable (labEnergy P) := by
  unfold labEnergy
  fun_prop

lemma weight_measurable (P : LabPoint) {φ : Lab → ℂ} (h : Measurable φ) :
    Measurable (weightedWave P φ) := by
  unfold weightedWave labEnergy; fun_prop

lemma weighted_wave_sq (P : LabPoint) (φ : Wave) (x : Lab) :
    ‖weightedWave P φ x‖^2 = regularEnergy P φ x := by
  rw [weightedWave,amplitude_sq,Real.sq_sqrt (lab_energy_positive P x).le,regularEnergy]

lemma weight_sub_wave (P : LabPoint) (φ ψ : Wave) :
    weightedWave P (φ-ψ) = weightedWave P φ - weightedWave P ψ := by
  funext x
  rw [Pi.sub_apply,weightedWave,weightedWave,weightedWave,Pi.sub_apply,smul_sub]

lemma regular_mass (P : LabPoint) (φ : Wave) :
    regularCost P φ = massNorm (weightedWave P φ) := by
  simp only [massNorm,weighted_wave_sq,regularCost]

lemma regular_nonneg (P : LabPoint) (φ : Wave) : 0 ≤ regularCost P φ :=
  (regular_mass P φ).symm ▸ mass_norm_nonneg (weightedWave P φ)

lemma regular_cost_sub_comm (P : LabPoint) (φ ψ : Wave) :
    regularCost P (φ-ψ) = regularCost P (ψ-φ) := by
  rw [regular_mass,regular_mass,weight_sub_wave,weight_sub_wave,mass_sub_comm]

lemma regular_ae_zero (P : LabPoint) {φ : Wave} (h : φ =ᵐ[volume] 0) :
    regularCost P φ = 0 := by
  rw [regularCost,← integral_zero Lab ℝ (μ:=volume)]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [regularEnergy,hx]

lemma regular_sub_integrable (P : LabPoint) {φ ψ : Lab → ℂ}
    (hf : Measurable φ) (hg : Measurable ψ)
    (hi : Integrable (regularEnergy P φ)) (hj : Integrable (regularEnergy P ψ)) :
    Integrable (regularEnergy P (φ-ψ)) :=
  weighted_sub (energy_measurable P) (fun x => (lab_energy_positive P x).le) hf hg hi hj

lemma regular_L2 (P : LabPoint) {φ : Lab → ℂ}
    (hf : Measurable φ) (hi : Integrable (regularEnergy P φ)) :
    Integrable (fun x => ‖φ x‖^2) :=
  wave_L2 hf ((wave_H1_iff P hf).mpr hi)

lemma regular_cost_lb (P : LabPoint) {φ : Lab → ℂ}
    (hf : Measurable φ) (hi : Integrable (regularEnergy P φ)) :
    P.μ * massNorm φ ≤ regularCost P φ := by
  rw [massNorm,← integral_const_mul]
  exact integral_mono ((regular_L2 P hf hi).const_mul _) hi
    (fun x => mul_le_mul_of_nonneg_right (lab_energy_lower P x) (sq_nonneg _))

theorem regular_complete (P : LabPoint) {φ : ℕ → Lab → ℂ}
    (hm : ∀ n, Measurable (φ n)) (hi : ∀ n, Integrable (regularEnergy P (φ n)))
    (hc : EnergyCauchy (regularCost P) φ) :
    ∃ f : Lab → ℂ, Measurable f ∧ Integrable (regularEnergy P f) ∧
      Tendsto (fun n => regularCost P (φ n-f)) atTop (𝓝 0) ∧
      Tendsto (fun n => massNorm (φ n-f)) atTop (𝓝 0) := by
  have hh : EnergyCauchy massNorm (fun n => weightedWave P (φ n)) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun n hn m hk => ?_⟩
    rw [← weight_sub_wave,← regular_mass]
    exact hN n hn m hk
  obtain ⟨g,hg,hj,ht⟩ := mass_complete (fun n => weight_measurable P (hm n))
    (fun n => by simpa only [weighted_wave_sq] using hi n) hh
  let f := fun x => (√(labEnergy P x))⁻¹ • g x
  have he : weightedWave P f = g := by
    funext x
    exact smul_inv_smul₀ (Real.sqrt_pos.mpr (lab_energy_positive P x)).ne' _
  have hf : Measurable f := by unfold f labEnergy; fun_prop
  have hk : Integrable (regularEnergy P f) := by
    apply hj.congr
    filter_upwards with x
    rw [← weighted_wave_sq,he]
  have hl : Tendsto (fun n => regularCost P (φ n-f)) atTop (𝓝 0) := by
    simp_rw [regular_mass,weight_sub_wave,he]
    exact ht
  refine ⟨f,hf,hk,hl,?_⟩
  have hb := hl.div_const P.μ
  rw [zero_div] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => mass_norm_nonneg _)
  intro n
  apply (le_div_iff₀ P.shift).mpr
  rw [mul_comm]
  exact regular_cost_lb P ((hm n).sub hf) (regular_sub_integrable P (hm n) hf (hi n) hk)

end
end Stability
