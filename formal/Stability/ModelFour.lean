import Stability.PhysicalModel
import Stability.ProductRegular

/-! Term-by-term comparison of the independent L² specification with the source form in momentum variables. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {Q : MSPoint} {ψ φ : L X} {ξ : L Y} {w : Regularity}

lemma contact_weight (w : Regularity) : RegularWeight (Contact.weight w) := by
  cases w with
  | isotropic =>
    change RegularWeight waveWeight
    exact ⟨by unfold waveWeight; fun_prop, fun _ => le_rfl,
      fun R => ⟨max 0 R,le_max_left _ _,fun _ h => h.le.trans (le_max_right _ _)⟩⟩
  | species => exact species_regular_weight
  | particles => exact product_regular_weight

lemma contact_inputs_four :
    inputs4 w φ ξ ↔ MSWeighted (Contact.weight w) φ ξ := by
  constructor
  · rintro ⟨hf,hg,hh⟩
    exact ⟨hf,(Lp.stronglyMeasurable φ).measurable,hg,
      (Lp.stronglyMeasurable ξ).measurable,hh⟩
  intro h
  exact ⟨h.fermionic,h.regular,h.charge.finite⟩

lemma contact_domain_four (h : inputs4 w φ ξ) : MSDomain φ ξ :=
  weighted_to_ms (contact_weight w) _ _ (contact_inputs_four.mp h)

lemma contact_div (z : ℂ) (x : ℝ) : z / x = (1/x : ℝ) • z := by
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,one_div,div_eq_mul_inv,mul_comm]

lemma contact_split_four (Q : MSPoint) :
    split4 Q.m Q.μ ψ φ ξ ↔ ⇑ψ =ᵐ[volume] msWave Q φ ξ := by
  have he (x : Lab) : c11 ξ x - c12 ξ x - c21 ξ x + c22 ξ x =
      ms11 ξ x - ms21 ξ x - ms12 ξ x + ms22 ξ x := by
    rw [sub_right_comm]
    rfl
  simp only [split4,he,contact_div]
  rfl

lemma contact_exchanges (Q : MSPoint) (ξ : L Y) :
    exchange4 Q.m Q.μ ξ c21 = msEntry Q ξ (ms21 ξ) ∧
    exchange4 Q.m Q.μ ξ c12 = msEntry Q ξ (ms12 ξ) ∧
    exchange4 Q.m Q.μ ξ c22 = msEntry Q ξ (ms22 ξ) := by
  unfold exchange4
  simp only [contact_div]
  exact ⟨rfl,rfl,rfl⟩

lemma contact_power (Q : MSPoint) : (Q.m/(Q.m+1))^((3:ℝ)/2) = msB Q * √(msB Q) := by
  change msB Q ^ ((3:ℝ)/2) = _
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add (ms_B_pos Q),
    Real.rpow_one,Real.sqrt_eq_rpow]

lemma contact_charge_four (Q : MSPoint) (ξ : L Y) :
    charge4 Q.m Q.μ ξ = msT Q ξ := by
  obtain ⟨h₁,h₂,h₃⟩ := contact_exchanges Q ξ
  have hr : ↑(msPhi1 Q ξ + msPhi2 Q ξ + msPhi3 Q ξ).re =
      msPhi1 Q ξ + msPhi2 Q ξ + msPhi3 Q ξ := by
    obtain ⟨a,b,c⟩ := ms_real Q ξ
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (by simp [a,b,c]))
  rw [charge4,h₁,h₂,h₃,contact_power,msT,Complex.ofReal_add,hr]
  change (msPhi0 Q ξ : ℂ) + msPhi1 Q ξ + msPhi2 Q ξ - _ = _
  rw [msPhi3]
  abel

lemma contact_energy_four {γ : ℝ} (h : split4 Q.m Q.μ ψ φ ξ) :
    energy4 Q.m Q.μ γ ψ φ ξ = msForm Q γ φ ξ := by
  have hn : ‖ψ‖^2 = massNorm (msWave Q φ ξ) :=
    (class_sq ψ).trans (norm_congr_ae ((contact_split_four Q).mp h))
  rw [energy4,hn,class_sq ξ,contact_charge_four,msForm]
  simp only [kinetic4,free4,msH,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_ofNat]

lemma contact_kinetic_finite (Q : MSPoint) (h : inputs4 w φ ξ) :
    Integrable (kinetic4 Q.m Q.μ φ) := by
  have hd := contact_domain_four h
  have hi := (wave_H1_iff (msLab Q) hd.measurable).mp hd.regular
  apply (hi.div_const (msB Q)).congr
  filter_upwards with x
  rw [regularEnergy,ms_lab_energy,mul_assoc,mul_div_cancel_left₀ _ (ms_B_pos Q).ne']
  rfl

end
end Stability

