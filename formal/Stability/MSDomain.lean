import Stability.MSEquality

/-! The laboratory domain is exactly the parametrization by a Fourier H¹
regular part and a Fourier H^(1/2) charge in the original units. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

lemma min_lab_bound (P : LabPoint) (x : Lab) :
    min P.μ (min P.a (1-P.a)) * waveWeight x ≤ labEnergy P x ∧
    labEnergy P x ≤ (1+P.μ) * waveWeight x := by
  let c := min P.μ (min P.a (1-P.a))
  have hc : c ≤ P.μ := min_le_left _ _
  have ha : c ≤ P.a := (min_le_right _ _).trans (min_le_left _ _)
  have hb : c ≤ 1-P.a := (min_le_right _ _).trans (min_le_right _ _)
  have hμ := P.shift
  have hp := P.pos
  have ht := P.small
  have le (a b d : ℝ) (h₁ : a ≤ b) (h₂ : a ≤ d) (h₃ : a ≤ P.μ) :
      a*waveWeight x ≤ b*(‖x.1.1‖^2+‖x.1.2‖^2) + d*(‖x.2.1‖^2+‖x.2.2‖^2) + P.μ := by
    unfold waveWeight
    linarith only [h₃,mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ ‖x.1.1‖^2+‖x.1.2‖^2 by positivity),mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ ‖x.2.1‖^2+‖x.2.2‖^2 by positivity)]
  refine ⟨le c _ _ hb ha hc,?_⟩
  unfold labEnergy waveWeight
  linarith only [mul_le_mul_of_nonneg_right (show 1-P.a ≤ 1+P.μ by linarith)
    (show 0 ≤ ‖x.1.1‖^2+‖x.1.2‖^2 by positivity),mul_le_mul_of_nonneg_right
    (show P.a ≤ 1+P.μ by linarith) (show 0 ≤ ‖x.2.1‖^2+‖x.2.2‖^2 by positivity)]

lemma wave_H1_iff (P : LabPoint) {φ : Lab → ℂ} (hm : Measurable φ) :
    Integrable (fun x => waveWeight x*‖φ x‖^2) ↔ Integrable (regularEnergy P φ) := by
  constructor
  · intro h
    apply (h.const_mul (1+P.μ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold regularEnergy labEnergy; fun_prop
    filter_upwards with x
    have := lab_energy_positive P x
    rw [regularEnergy,Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_lab_bound P x).2 (sq_nonneg _)
  intro h
  let c := min P.μ (min P.a (1-P.a))
  have hp : 0 < c := lt_min P.shift (lt_min P.pos (sub_pos.mpr P.small))
  apply (h.div_const c).mono'
  · apply Measurable.aestronglyMeasurable
    unfold waveWeight; fun_prop
  filter_upwards with x
  have : 0 ≤ waveWeight x := by unfold waveWeight; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),le_div_iff₀ hp,
    mul_comm _ c,← mul_assoc,regularEnergy]
  exact mul_le_mul_of_nonneg_right (min_lab_bound P x).1 (sq_nonneg _)

lemma wave_L2 {φ : Lab → ℂ} (hm : Measurable φ)
    (h : Integrable (fun x => waveWeight x*‖φ x‖^2)) :
    Integrable (fun x => ‖φ x‖^2) := by
  apply h.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply le_mul_of_one_le_left (sq_nonneg _)
  unfold waveWeight
  linarith [sq_nonneg ‖x.1.1‖,sq_nonneg ‖x.1.2‖,sq_nonneg ‖x.2.1‖,sq_nonneg ‖x.2.2‖]

lemma L2_sub {X : Type*} [MeasureSpace X] {u v : X → ℂ}
    (hm : Measurable u) (hn : Measurable v) (hu : Integrable (fun x => ‖u x‖^2))
    (hv : Integrable (fun x => ‖v x‖^2)) : Integrable (fun x => ‖(u-v) x‖^2) := by
  simpa only [one_mul,Pi.sub_apply] using sub_energy_integrable hm hn
    (w:=fun _ => 1) measurable_const (fun _ => zero_le_one)
    (by simpa only [one_mul] using hu) (by simpa only [one_mul] using hv)

lemma L2_add {X : Type*} [MeasureSpace X] {u v : X → ℂ}
    (hm : Measurable u) (hn : Measurable v) (hu : Integrable (fun x => ‖u x‖^2))
    (hv : Integrable (fun x => ‖v x‖^2)) : Integrable (fun x => ‖(u+v) x‖^2) := by
  have hh : Integrable (fun x => ‖(-v) x‖^2) := by simpa only [Pi.neg_apply,norm_neg] using hv
  simpa only [sub_neg_eq_add] using L2_sub (v:=-v) hm hn.neg hu hh

lemma ms_admissible (Q : MSPoint) {φ : Wave} {ξ : LabCharge} (h : MSDomain φ ξ) :
    Admissible (msLab Q) (msWave Q φ ξ) (amplitude (msB Q) ξ) := by
  have hs := singular_admissible (msLab Q) (amplitude_initial (msB Q) h.charge)
  refine ⟨hs.charge,?_,?_,?_⟩
  · rw [msWave,← ms_g_singular]
    exact h.measurable.add hs.measurable
  · rw [msWave,← ms_g_singular]
    exact L2_add h.measurable hs.measurable (wave_L2 h.measurable h.regular) hs.finite
  rw [fullDensity,ms_regular_part]
  exact (wave_H1_iff (msLab Q) h.measurable).mp h.regular

theorem ms_surjective (Q : MSPoint) {ψ : Wave} {u : LabCharge}
    (hf : AEFermionic ψ) (ha : Admissible (msLab Q) ψ u) :
    ∃ φ ξ, MSDomain φ ξ ∧ msWave Q φ ξ = ψ ∧ amplitude (msB Q) ξ = u := by
  let ξ := amplitude (msB Q)⁻¹ u
  let φ := regularPart (msLab Q) ψ u
  have he : amplitude (msB Q) ξ = u := by
    funext q
    simp only [amplitude,ξ,smul_smul,mul_inv_cancel₀ (ms_B_pos Q).ne',one_smul]
  have hm : Measurable φ := ha.measurable.sub (singular_measurable _ ha.charge.measurable)
  refine ⟨φ,ξ,⟨fermionic_sub_ae hf (fermionic_ae (singular_fermionic _ _)),hm,
    (wave_H1_iff (msLab Q) hm).mpr ha.regular,amplitude_initial _ ha.charge⟩,?_,he⟩
  rw [msWave,← ms_g_singular,he]
  exact sub_add_cancel _ _

theorem ms_domain_iff (Q : MSPoint) (ψ : Wave) (u : LabCharge) :
    (AEFermionic ψ ∧ Admissible (msLab Q) ψ u) ↔
      ∃ φ ξ, MSDomain φ ξ ∧ msWave Q φ ξ = ψ ∧ amplitude (msB Q) ξ = u := by
  refine ⟨fun h => ms_surjective Q h.1 h.2,?_⟩
  rintro ⟨φ,ξ,h,rfl,rfl⟩
  exact ⟨ms_fermionic Q h,ms_admissible Q h⟩

theorem ms_unique (Q : MSPoint) (γ : ℝ) {φ τ : Wave} {ξ ζ : LabCharge}
    (h : MSDomain φ ξ) (k : MSDomain τ ζ) (he : msWave Q φ ξ =ᵐ[volume] msWave Q τ ζ) :
    msForm Q γ φ ξ = msForm Q γ τ ζ := by
  apply mul_left_cancel₀ (ms_B_pos Q).ne'
  rw [← ms_form_scale _ _ _ h.charge,← ms_form_scale _ _ _ k.charge]
  exact full_unique _ (ms_admissible Q h) (ms_admissible Q k) he

end
end Stability
