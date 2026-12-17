import Stability.CDFForm

/-! Exact domain correspondence, absolute convergence of the separate
terms, and equality of the two trimer form values. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

lemma trio_weights (P : LabPoint) (p : Pair3) :
    min P.μ (1-P.a) * trioWaveWeight p ≤ trioEnergy P.a P.μ p ∧
    trioEnergy P.a P.μ p ≤ (2+P.μ)*trioWaveWeight p := by
  have ht := trimer_kinetic_lower P.pos p.1 p.2
  have hi : 0 ≤ ‖p.1‖^2+‖p.2‖^2 := by positivity
  have he : trimerKinetic P.a p.1 p.2 ≤ 2*(‖p.1‖^2+‖p.2‖^2) := by
    unfold trimerKinetic
    linarith only [mul_le_mul_of_nonneg_left (twice_dot_le p.1 p.2) P.pos.le,
      mul_le_mul_of_nonneg_left (le_abs_self ⟪p.1,p.2⟫) P.pos.le,
      mul_le_mul_of_nonneg_right P.small.le hi]
  unfold trioWaveWeight trioEnergy
  constructor
  · linarith only [ht,min_le_left P.μ (1-P.a),mul_le_mul_of_nonneg_right
      (min_le_right P.μ (1-P.a)) hi]
  linarith only [he,mul_nonneg P.shift.le hi]

lemma trio_wave_iff (P : LabPoint) {φ : Pair3 → ℂ} (h : Measurable φ) :
    Integrable (fun p => trioWaveWeight p * ‖φ p‖^2) ↔
    Integrable (fun p => trioEnergy P.a P.μ p * ‖φ p‖^2) := by
  constructor
  · intro hi
    apply (hi.const_mul (2+P.μ)).mono'
      ((trio_energy_measurable _ _).mul (h.norm.pow_const _)).aestronglyMeasurable
    filter_upwards with p
    have := trio_energy_pos P p
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (trio_weights P p).2 (sq_nonneg _)
  intro hi
  have hp := lt_min P.shift (sub_pos.mpr P.small)
  apply (hi.div_const (min P.μ (1-P.a))).mono'
  · apply Measurable.aestronglyMeasurable; unfold trioWaveWeight; fun_prop
  filter_upwards with p
  have : 0 ≤ trioWaveWeight p := by unfold trioWaveWeight; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),le_div_iff₀ hp,mul_comm _ (min _ _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (trio_weights P p).1 (sq_nonneg _)

theorem cdf_domain (Q : MSPoint) (ψ : TrioWave) (ξ : Vector3) :
    CDFDomain Q ψ ξ ↔ TrioAEFermionic ψ ∧ TrioAdmissible (cdfPoint Q) ψ ξ := by
  constructor
  · intro h
    refine ⟨h.fermionic,⟨⟨h.charge,h.weighted⟩,h.measurable,h.finite,?_⟩⟩
    apply (trio_wave_iff (cdfPoint Q) (trio_regular_measurable _ h.measurable h.charge)).mp
    rw [← cdf_regular]
    exact h.regular
  rintro ⟨he,h⟩
  refine ⟨he,h.measurable,h.finite,h.charge.1,h.charge.2,?_⟩
  rw [cdf_regular]
  exact (trio_wave_iff (cdfPoint Q)
    (trio_regular_measurable _ h.measurable h.charge.1)).mpr h.regular

lemma cdf_split_reg (Q : MSPoint) {ψ : TrioWave} {ξ : Vector3} (h : CDFDomain Q ψ ξ) :
    Integrable (fun p => cdfH Q p * ‖cdfRegular Q ψ ξ p‖^2) ∧
    Integrable (fun p => ‖cdfRegular Q ψ ξ p‖^2) ∧
    (∫ p, cdfH Q p * ‖cdfRegular Q ψ ξ p‖^2) + Q.μ*massNorm (cdfRegular Q ψ ξ) =
    (∫ p, trioDensity (cdfPoint Q) ψ ξ p) := by
  have ha := ((cdf_domain Q ψ ξ).mp h).2
  have hh : Integrable (fun p => ‖cdfRegular Q ψ ξ p‖^2) := by
    have hm : Measurable (cdfRegular Q ψ ξ) := by
      rw [cdf_regular]
      exact trio_regular_measurable _ h.measurable h.charge
    apply h.regular.mono' (hm.norm.pow_const _).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _)
      (by unfold trioWaveWeight; linarith [sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖])
  have he : trioDensity (cdfPoint Q) ψ ξ = fun p =>
      cdfH Q p*‖cdfRegular Q ψ ξ p‖^2 + Q.μ*‖cdfRegular Q ψ ξ p‖^2 := by
    funext p
    rw [trioDensity,cdf_kinetic,cdf_regular,trioEnergy,add_mul]
    rfl
  have hi : Integrable (fun p => cdfH Q p * ‖cdfRegular Q ψ ξ p‖^2) := by
    apply (ha.regular.sub (hh.const_mul Q.μ)).congr
    filter_upwards with p
    rw [Pi.sub_apply,he,add_sub_cancel_right]
  refine ⟨hi,hh,?_⟩
  rw [he,integral_add hi (hh.const_mul Q.μ),integral_const_mul,massNorm]

lemma cdf_split_diag (Q : MSPoint) (γ : ℝ) {ξ : Vector3} (hξ : TrioInitial ξ) :
    Integrable (fun x => ‖ξ x‖^2 * (γ+cdfL Q x)) ∧
    cdfDiag Q γ ξ = γ*massNorm ξ +
      2*π^2*singleCost (singleD (cdfPoint Q).a (cdfPoint Q).μ) ξ := by
  let P := cdfPoint Q
  have hi := (trio_initial_iff.mp hξ).2.const_mul γ
  have hd := (trio_diag_integrable P.pos P.small P.shift.le hξ).const_mul (2*π^2)
  have he (x : Momentum) : ‖ξ x‖^2 * (γ+cdfL Q x) =
      γ*‖ξ x‖^2 + 2*π^2*(singleD P.a P.μ x * ‖ξ x‖^2) := by
    rw [cdf_length]; unfold P; ring
  unfold cdfDiag
  simp_rw [he]
  exact ⟨hi.add hd,by rw [integral_add hi hd,integral_const_mul,integral_const_mul]; rfl⟩

theorem cdf_off_integrable (Q : MSPoint) {ξ : Vector3} (hξ : TrioInitial ξ) :
    Integrable (cdfEntry Q ξ) := by
  let P := cdfPoint Q
  rw [cdf_entry_scaled]
  exact (physical_absolute P.pos P.small P.shift.le (trio_initial_iff.mp hξ).1).smul _

theorem cdf_form_equality (Q : MSPoint) (γ : ℝ) {ψ : TrioWave} {ξ : Vector3}
    (h : CDFDomain Q ψ ξ) :
    cdfForm Q γ ψ ξ = trioForm (cdfPoint Q) (γ/(2*π^2)) ψ ξ := by
  rw [cdfForm,trioForm,(cdf_split_reg Q h).2.2,(cdf_split_diag Q γ ⟨h.charge,h.weighted⟩).2,
    cdf_off_scaled,trioT,show (cdfPoint Q).μ = Q.μ from rfl]
  field_simp
  ring

end
end Stability

