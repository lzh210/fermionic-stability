import Stability.ChargePrice
import Stability.MSSharp

/-! At every fixed shift the zero regular part already suffices for collapse. This removes any ambiguity in the regular Sobolev space used in the definition of the model. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


variable {P : LabPoint} {α : ℝ}

theorem charge_arbitrarily_negative (h : ¬ ChargeLower P) (D : ℝ) :
    ∃ u : LabCharge, Initial u ∧ labT P u < -D*massNorm u := by
  have hn : ¬ ChargePrice P (-D/√P.μ) :=
    fun hc => h ((price_nonempty_iff P).mp ⟨_,hc⟩)
  rw [ChargePrice,div_mul_cancel₀ _ (Real.sqrt_pos.mpr P.shift).ne'] at hn
  push Not at hn
  exact hn

theorem pure_unbounded (h : ¬ ChargeLower P) (ν target : ℝ) :
    ∃ u : LabCharge, Initial u ∧ massNorm (singularWave P u) = 1 ∧
      fullForm P ν (singularWave P u) u < target := by
  let D := |ν|+2*|target|/√P.μ
  obtain ⟨u,hu,ht⟩ := charge_arbitrarily_negative h D
  have hμ := P.shift
  have hd : 0 ≤ D := by unfold D; positivity
  have hn : labT P u < 0 :=
    ht.trans_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (mass_norm_nonneg u))
  have hp := negative_singular_positive hu hn
  let c := (√(massNorm (singularWave P u)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  let v := amplitude c u
  have hv := amplitude_initial c hu
  have he : massNorm (singularWave P v) = 1 := by
    rw [amplitude_singular_norm]
    unfold c
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hg : labT P v < -D*massNorm v := by
    rw [amplitude_T,amplitude_mass,mul_left_comm (-D)]
    exact mul_lt_mul_of_pos_left ht (by positivity)
  have hk : labT P v + ν*massNorm v < -(2*|target|/√P.μ)*massNorm v := by
    dsimp only [D] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (le_abs_self ν) (mass_norm_nonneg v)]
  have hh := (singular_bounded P hv.measurable (initial_L2 hv)).2
  rw [he] at hh
  refine ⟨v,hv,he,?_⟩
  rw [singular_form,he,mul_one]
  calc
    _ < -P.μ+8*π^2*(-(2*|target|/√P.μ)*massNorm v) :=
      add_lt_add_left (mul_lt_mul_of_pos_left hk (by positivity)) _
    _ = -P.μ+(-|target|)*(16*π^2/√P.μ*massNorm v) := by ring
    _ ≤ -P.μ+(-|target|)*1 := add_le_add_left
      (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr (abs_nonneg _))) _
    _ ≤ target := by linarith [neg_abs_le target]

lemma ms_pure_domain {ξ : LabCharge} (h : Initial ξ) : MSDomain 0 ξ :=
  ⟨by constructor <;> simp,measurable_zero,by simp,h⟩

theorem ms_pure_unbounded (h : CriticalRatio α) (Q : MSPoint)
    (hm : Q.m ∉ Icc (1/α) α) (γ target : ℝ) :
    ∃ ξ : LabCharge, MSDomain 0 ξ ∧ massNorm (msWave Q 0 ξ) = 1 ∧
      msForm Q γ 0 ξ < target := by
  have hn : ¬ ChargeLower (msLab Q) := by
    intro hc
    apply hm
    apply (ms_ratio_iff Q h.1).mp
    apply (sharp_threshold h (msLab Q) 0).1.mp
    exact (unitary_stable_iff _).mpr fun _ hu => charge_lower_nonneg hc hu
  obtain ⟨u,hu,he,ht⟩ := pure_unbounded hn (msCoupling Q γ) (msB Q*target)
  let ξ := amplitude (msB Q)⁻¹ u
  have hξ := amplitude_initial (msB Q)⁻¹ hu
  have ha : amplitude (msB Q) ξ = u := by
    funext q
    simp only [amplitude,ξ,smul_smul,mul_inv_cancel₀ (ms_B_pos Q).ne',one_smul]
  have hw : msWave Q 0 ξ = singularWave (msLab Q) u := by
    rw [msWave,zero_add,← ms_g_singular,ha]
  refine ⟨ξ,ms_pure_domain hξ,by rwa [hw],?_⟩
  apply lt_of_mul_lt_mul_left _ (ms_B_pos Q).le
  rw [← ms_form_scale _ _ _ hξ,ha,hw]
  exact ht


def MSRestricted (Q : MSPoint) (γ : ℝ) (C : Wave → LabCharge → Prop) :=
  ∃ b : ℝ, ∀ φ ξ, C φ ξ → b*massNorm (msWave Q φ ξ) ≤ msForm Q γ φ ξ

theorem ms_restricted_iff (h : CriticalRatio α) (Q : MSPoint) (γ : ℝ)
    {C : Wave → LabCharge → Prop} (h₀ : ∀ ξ, Initial ξ → C 0 ξ)
    (h₁ : ∀ φ ξ, C φ ξ → MSDomain φ ξ) :
    MSRestricted Q γ C ↔ Q.m ∈ Icc (1/α) α := by
  constructor
  · rintro ⟨b,hb⟩
    by_contra hn
    obtain ⟨ξ,hξ,he,ht⟩ := ms_pure_unbounded h Q hn γ b
    have hh := hb _ _ (h₀ _ hξ.charge)
    rw [he,mul_one] at hh
    exact ht.not_ge hh
  intro hm
  exact ⟨_,fun φ ξ hξ => ms_lower h hm γ φ ξ (h₁ _ _ hξ)⟩

theorem verified_pure_collapse :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β=α) ∧
      13.6069656978993 < α ∧ α < 13.6069656978995 ∧
      ∀ (Q : MSPoint) (γ : ℝ),
        (∀ C : Wave → LabCharge → Prop, (∀ ξ, Initial ξ → C 0 ξ) →
          (∀ φ ξ, C φ ξ → MSDomain φ ξ) →
          (MSRestricted Q γ C ↔ Q.m ∈ Icc (1/α) α)) ∧
        (Q.m ∉ Icc (1/α) α → ∀ target : ℝ, ∃ ξ : LabCharge,
          MSDomain 0 ξ ∧ massNorm (msWave Q 0 ξ) = 1 ∧ msForm Q γ 0 ξ < target) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  exact ⟨α,h,hu,hl,hr,fun Q γ =>
    ⟨fun _ h₀ h₁ => ms_restricted_iff h Q γ h₀ h₁,fun hm => ms_pure_unbounded h Q hm γ⟩⟩


end
end Stability

