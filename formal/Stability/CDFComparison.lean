import Stability.CDFEquality
import Stability.MSSharp

/-! Direct comparison in the two original sets of variables. The
impurity mass in the 2+1 papers is measured in units of the mass
of an identical fermion. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

theorem cdf_shift {Q R : MSPoint} (hm : R.m = Q.m) (γ : ℝ) {ψ : TrioWave} {ξ : Vector3}
    (h : CDFDomain Q ψ ξ) : CDFDomain R ψ ξ ∧ cdfForm R γ ψ ξ = cdfForm Q γ ψ ξ := by
  have ha : (cdfPoint R).a = (cdfPoint Q).a := by simp [cdfPoint,withShift,msLab,hm]
  obtain ⟨hf,hv⟩ := trio_full_shift ha ((cdf_domain _ _ _).mp h).2 (γ/(2*π^2))
  have hd := (cdf_domain _ _ _).mpr ⟨h.fermionic,hf⟩
  exact ⟨hd,by rw [cdf_form_equality R γ hd,cdf_form_equality Q γ h,hv]⟩

theorem cdf_lower {α : ℝ} (h : CriticalRatio α) {Q : MSPoint} (hm : 1/α ≤ Q.m) (γ : ℝ) :
    CDFBound Q γ (-16*(max 0 (-γ))^2/π^4) := by
  intro ψ ξ hd
  have hr : (cdfPoint Q).a/(1-(cdfPoint Q).a) ≤ α := by
    rw [cdf_mass_ratio,div_le_iff₀ Q.mass,mul_comm]
    exact (div_le_iff₀ h.1).mp hm
  have he : -16*(max 0 (-γ))^2/π^4 = -64*(max 0 (-(γ/(2*π^2))))^2 := by
    have hk : max 0 (-(γ/(2*π^2))) = max 0 (-γ)/(2*π^2) := by
      rw [← neg_div,← max_div_div_right (by positivity),zero_div]
    rw [hk]
    field_simp
    ring
  rw [he,cdf_form_equality Q γ hd]
  exact trio_full_lower h hr ((cdf_domain _ _ _).mp hd).2 _

theorem cdf_unbounded {α : ℝ} (h : CriticalRatio α) {Q : MSPoint} (hm : Q.m < 1/α) (γ : ℝ) :
    CDFUnbounded Q γ := by
  intro target
  have hr : α < (cdfPoint Q).a/(1-(cdfPoint Q).a) := by
    rw [cdf_mass_ratio,lt_div_iff₀ Q.mass,mul_comm]
    exact (lt_div_iff₀ h.1).mp hm
  obtain ⟨ψ,ξ,hf,hv,hn,hh⟩ := trio_collapse h (cdfPoint Q) hr (γ/(2*π^2)) target
  have hd := (cdf_domain Q ψ ξ).mpr ⟨Eventually.of_forall hf,hv⟩
  exact ⟨ψ,ξ,hd,hn,by rwa [cdf_form_equality Q γ hd]⟩

theorem cdf_stable_iff {α : ℝ} (h : CriticalRatio α) (Q : MSPoint) (γ : ℝ) :
    CDFStable Q γ ↔ 1/α ≤ Q.m := by
  refine ⟨?_,fun hm => ⟨_,cdf_lower h hm γ⟩⟩
  rintro ⟨C,hC⟩
  by_contra! hm
  obtain ⟨ψ,ξ,hd,hn,hf⟩ := cdf_unbounded h hm γ C
  have hh := hC ψ ξ hd
  rw [hn,mul_one] at hh
  exact hf.not_ge hh

theorem cdf_threshold :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β = α) ∧
    13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (Q : MSPoint) (γ : ℝ), (CDFStable Q γ ↔ 1/α ≤ Q.m) ∧
      (1/α ≤ Q.m → ∀ ψ ξ, CDFDomain Q ψ ξ →
        (-16*(max 0 (-γ))^2/π^4)*massNorm ψ ≤ cdfForm Q γ ψ ξ) ∧
      (Q.m < 1/α → ∀ target : ℝ, ∃ ψ ξ, CDFDomain Q ψ ξ ∧ massNorm ψ = 1 ∧
        cdfForm Q γ ψ ξ < target) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  exact ⟨α,h,hu,hl,hr,fun Q γ =>
    ⟨cdf_stable_iff h Q γ,fun hm => cdf_lower h hm γ,fun hm => cdf_unbounded h hm γ⟩⟩

theorem original_forms_iff (P Q R : MSPoint) (hQ : Q.m = P.m) (hR : R.m = 1/P.m)
    (γ η ζ : ℝ) :
    MSStable P γ ↔ CDFStable Q η ∧ CDFStable R ζ := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  rw [ms_stability_iff h,cdf_stable_iff h,cdf_stable_iff h,hQ,hR,mem_Icc,
    div_le_div_iff₀ h.1 P.mass,one_mul,one_mul]

theorem original_forms_heavy (P Q : MSPoint) (hp : P.m ≤ 1) (hQ : Q.m = P.m)
    (γ η : ℝ) : MSStable P γ ↔ CDFStable Q η := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  have hh : P.m ≤ α := by linarith [(critical_ratio_bracket h).1]
  rw [ms_stability_iff h,cdf_stable_iff h,hQ,mem_Icc,and_iff_left hh]

end
end Stability

