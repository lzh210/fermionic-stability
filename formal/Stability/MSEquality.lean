import Stability.MSForm

/-! Each complex exchange in the published normalization is absolutely
integrable and real. The two full quadratic forms agree up to the energy
unit b = m/(1+m). -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

lemma lab_term_real (P : LabPoint) (ξ : LabCharge) {σ : Lab → Lab}
    (h : MeasurePreserving σ volume volume) (hi : Function.Involutive σ)
    (hh : ∀ x, labEnergy P (σ x) = labEnergy P x) :
    conj (∫ x, labTerm P σ ξ x) = ∫ x, labTerm P σ ξ x := by
  rw [← integral_conj]
  refine Eq.trans ?_ (h.integral_comp (involution_embedding h.measurable hi) (labTerm P σ ξ))
  apply integral_congr_ae
  filter_upwards with x
  simp only [labTerm,hi x,hh,Complex.real_smul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    mul_comm (ξ (site x))]

lemma ms_entry_scaled (Q : MSPoint) (ξ : LabCharge) (σ : Lab → Lab)
    (w : Wave) (h : ∀ x, w x = ξ (site (σ x))) :
    msEntry Q ξ w = msB Q • labTerm (msLab Q) σ ξ := by
  funext x
  have hb := ms_B_pos Q
  rw [msEntry,Pi.smul_apply,labTerm,ms_lab_energy,smul_smul,h,
    show msB Q*(1/(msB Q*(msH Q x+Q.μ))) = 1/(msH Q x+Q.μ) by
      rw [one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul,one_div]]
  rfl

theorem ms_integrable (Q : MSPoint) {ξ : Site → ℂ} (h : Initial ξ) :
    Integrable (fun q => ‖ξ q‖^2*msD Q q) ∧
    Integrable (msEntry Q ξ (ms21 ξ)) ∧ Integrable (msEntry Q ξ (ms12 ξ)) ∧
    Integrable (msEntry Q ξ (ms22 ξ)) := by
  rw [ms_entry_scaled Q ξ heavySwap (ms21 ξ) (fun _ => rfl),
    ms_entry_scaled Q ξ lightSwap (ms12 ξ) (fun _ => rfl),
    ms_entry_scaled Q ξ bothSwap (ms22 ξ) (fun _ => rfl)]
  refine ⟨?_,(lab_heavy_integrable _ h).smul _,(lab_light_integrable _ h).smul _,
    (lab_double_integrable _ h).smul _⟩
  apply ((lab_diag_integrable (msLab Q) h).div_const (√(msB Q))).congr
  filter_upwards with q
  have := ms_B_pos Q
  rw [labDiag,ms_lab_diag]
  field_simp

lemma ms_exchange_scale (Q : MSPoint) (ξ : LabCharge) :
    msPhi1 Q ξ = msB Q • (∫ x, labTerm (msLab Q) heavySwap ξ x) ∧
    msPhi2 Q ξ = msB Q • (∫ x, labTerm (msLab Q) lightSwap ξ x) ∧
    msPhi3 Q ξ = -(msB Q • (∫ x, labTerm (msLab Q) bothSwap ξ x)) := by
  simp only [msPhi1,msPhi2,msPhi3,
    ms_entry_scaled Q ξ heavySwap (ms21 ξ) (fun _ => rfl),
    ms_entry_scaled Q ξ lightSwap (ms12 ξ) (fun _ => rfl),
    ms_entry_scaled Q ξ bothSwap (ms22 ξ) (fun _ => rfl),Pi.smul_apply,integral_smul,and_self]

theorem ms_real (Q : MSPoint) (ξ : LabCharge) :
    (msPhi1 Q ξ).im = 0 ∧ (msPhi2 Q ξ).im = 0 ∧ (msPhi3 Q ξ).im = 0 := by
  obtain ⟨e₁,e₂,e₃⟩ := ms_exchange_scale Q ξ
  have h₁ := Complex.conj_eq_iff_im.mp
    (lab_term_real (msLab Q) ξ preserving_heavy (fun _ => rfl) (lab_heavy _))
  have h₂ := Complex.conj_eq_iff_im.mp
    (lab_term_real (msLab Q) ξ preserving_light (fun _ => rfl) (lab_light _))
  have h₃ := Complex.conj_eq_iff_im.mp
    (lab_term_real (msLab Q) ξ preserving_both (fun _ => rfl) (lab_both _))
  simp [e₁,e₂,e₃,h₁,h₂,h₃]

lemma lab_cross_real (P : LabPoint) {ξ : Site → ℂ} (h : Initial ξ) :
    (∫ x, labCross P ξ x) = ((∫ x, labTerm P heavySwap ξ x) +
      (∫ x, labTerm P lightSwap ξ x) - (∫ x, labTerm P bothSwap ξ x)).re := by
  have ha := lab_heavy_integrable P h
  have hb := lab_light_integrable P h
  have hc := lab_double_integrable P h
  have hd : Integrable (fun x => labTerm P heavySwap ξ x + labTerm P lightSwap ξ x) :=
    ha.add hb
  rw [lab_cross_expansion,← integral_add ha hb,← integral_sub hd hc]
  exact integral_re (hd.sub hc)

theorem ms_T_scale (Q : MSPoint) {ξ : Site → ℂ} (h : Initial ξ) :
    msT Q ξ = 2*π^2*msB Q*labT (msLab Q) ξ := by
  have hd : labDiag (msLab Q) ξ = fun q => √(msB Q)*(‖ξ q‖^2*msD Q q) := by
    funext q
    rw [labDiag,ms_lab_diag]
    ring
  obtain ⟨e₁,e₂,e₃⟩ := ms_exchange_scale Q ξ
  rw [msT,msPhi0,labT,hd,integral_const_mul,lab_cross_real _ h,e₁,e₂,e₃]
  simp only [Complex.add_re,Complex.neg_re,Complex.sub_re,Complex.smul_re,smul_eq_mul]
  field_simp
  ring

theorem ms_form_scale (Q : MSPoint) (γ : ℝ) (φ : Wave) {ξ : Site → ℂ} (h : Initial ξ) :
    fullForm (msLab Q) (msCoupling Q γ) (msWave Q φ ξ) (amplitude (msB Q) ξ) =
      msB Q*msForm Q γ φ ξ := by
  have hd : fullDensity (msLab Q) (msWave Q φ ξ) (amplitude (msB Q) ξ) =
      fun x => msB Q*((msH Q x+Q.μ)*‖φ x‖^2) := by
    funext x
    rw [fullDensity,ms_regular_part,regularEnergy,ms_lab_energy,mul_assoc]
  have hb := ms_B_pos Q
  rw [fullForm,hd,integral_const_mul,amplitude_T,amplitude_mass,msForm,ms_T_scale _ h,
    msCoupling,show (msLab Q).μ = msB Q*Q.μ from rfl]
  field_simp
  ring

end
end Stability
