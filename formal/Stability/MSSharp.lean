import Stability.MSDomain

/-! Sharp threshold in the original mass and interaction variables
of Moser and Seiringer, including the two critical masses. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

theorem ms_shift {Q R : MSPoint} (hm : R.m = Q.m) (γ : ℝ)
    {φ : Wave} {ξ : LabCharge} (h : MSDomain φ ξ) :
    ∃ τ, MSDomain τ ξ ∧ msWave R τ ξ = msWave Q φ ξ ∧
      msForm R γ τ ξ = msForm Q γ φ ξ := by
  have ha : (msLab R).a = (msLab Q).a := by simp [msLab,hm]
  have hb : msB R = msB Q := by simp [msB,hm]
  have hc : msCoupling R γ = msCoupling Q γ := by rw [msCoupling,msCoupling,hb]
  obtain ⟨had,he⟩ := full_shift ha (ms_admissible Q h) (msCoupling Q γ)
  obtain ⟨τ,ζ,k,hw,hu⟩ := ms_surjective R (ms_fermionic Q h) had
  have hz : ζ = ξ := by
    funext q
    have hv := congrFun hu q
    rw [amplitude,amplitude,hb] at hv
    simpa only [inv_smul_smul₀ (ms_B_pos Q).ne'] using
      congrArg (fun z : ℂ => (msB Q)⁻¹ • z) hv
  subst ζ
  refine ⟨τ,k,hw,?_⟩
  apply mul_left_cancel₀ (ms_B_pos R).ne'
  rw [← ms_form_scale R γ τ h.charge,hw,hu,hc,he,ms_form_scale Q γ φ h.charge,hb]

lemma ms_ratio_iff (Q : MSPoint) {α : ℝ} (hp : 0 < α) :
    (msLab Q).a/(1-(msLab Q).a) ∈ Icc (1/α) α ↔ Q.m ∈ Icc (1/α) α := by
  have hm := Q.mass
  rw [ms_lab_ratio,mem_Icc,mem_Icc,div_le_div_iff₀ hp hm,div_le_iff₀ hm,div_le_iff₀ hp,
    one_mul,one_mul,mul_comm α Q.m,and_comm]

theorem ms_bound_iff (Q : MSPoint) (γ C : ℝ) :
    MSBound Q γ C ↔ BoundAt (msLab Q) (msCoupling Q γ) (msB Q*C) := by
  constructor
  · intro h ψ u hf ha
    obtain ⟨φ,ξ,hd,rfl,rfl⟩ := ms_surjective Q (fermionic_ae hf) ha
    rw [ms_form_scale _ _ _ hd.charge,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h φ ξ hd) (ms_B_pos Q).le
  intro h φ ξ hd
  have hh := bound_at_ae h (ms_fermionic Q hd) (ms_admissible Q hd)
  rw [ms_form_scale _ _ _ hd.charge,mul_assoc] at hh
  exact le_of_mul_le_mul_left hh (ms_B_pos Q)

theorem ms_stability_iff {α : ℝ} (h : CriticalRatio α) (Q : MSPoint) (γ : ℝ) :
    MSStable Q γ ↔ Q.m ∈ Icc (1/α) α := by
  rw [← ms_ratio_iff Q h.1,← (sharp_threshold h (msLab Q) (msCoupling Q γ)).1]
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨_,(ms_bound_iff Q γ C).mp hC⟩
  rintro ⟨C,hC⟩
  refine ⟨C/msB Q,(ms_bound_iff Q γ _).mpr ?_⟩
  rwa [mul_div_cancel₀ C (ms_B_pos Q).ne']

theorem ms_charge_lower {α : ℝ} (h : CriticalRatio α) {Q : MSPoint}
    (hm : Q.m ∈ Icc (1/α) α) {ξ : LabCharge} (hξ : Initial ξ) :
    2*π^2*(msB Q*√(msB Q))*√Q.μ/50*massNorm ξ ≤ msT Q ξ := by
  have hc := sharp_charge h ((ms_ratio_iff Q h.1).mpr hm) ξ hξ
  have hb := ms_B_pos Q
  rw [ms_T_scale _ hξ]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [show (msLab Q).μ = msB Q*Q.μ from rfl,Real.sqrt_mul hb.le]
  ring

theorem ms_lower {α : ℝ} (h : CriticalRatio α) {Q : MSPoint}
    (hm : Q.m ∈ Icc (1/α) α) (γ : ℝ) :
    MSBound Q γ (-625*(max 0 (-γ))^2/(π^4*(msB Q)^3)) := by
  apply (ms_bound_iff Q γ _).mpr
  have hb := ms_B_pos Q
  have he : msB Q*(-625*(max 0 (-γ))^2/(π^4*(msB Q)^3)) =
      -2500*(max 0 (-msCoupling Q γ))^2 := by
    have hn : max 0 (-msCoupling Q γ) = max 0 (-γ)/(2*π^2*msB Q) := by
      rw [msCoupling,← neg_div,← max_div_div_right (by positivity),zero_div]
    rw [hn]
    field_simp
    ring
  rw [he]
  exact (sharp_threshold h (msLab Q) (msCoupling Q γ)).2.1 ((ms_ratio_iff Q h.1).mpr hm)

theorem ms_unbounded {α : ℝ} (h : CriticalRatio α) {Q : MSPoint}
    (hm : Q.m ∉ Icc (1/α) α) (γ : ℝ) : MSUnbounded Q γ := by
  have hn := (ms_ratio_iff Q h.1).not.mpr hm
  intro target
  obtain ⟨ψ,u,hf,ha,hw,he⟩ :=
    (sharp_threshold h (msLab Q) (msCoupling Q γ)).2.2 hn (msB Q*target)
  obtain ⟨φ,ξ,hd,rfl,rfl⟩ := ms_surjective Q (fermionic_ae hf) ha
  rw [ms_form_scale _ _ _ hd.charge] at he
  exact ⟨φ,ξ,hd,hw,lt_of_mul_lt_mul_left he (ms_B_pos Q).le⟩

theorem moser_seiringer_threshold :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β = α) ∧
    13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (Q : MSPoint) (γ : ℝ),
      (MSStable Q γ ↔ Q.m ∈ Icc (1/α) α) ∧
      (Q.m ∈ Icc (1/α) α → ∀ φ ξ, MSDomain φ ξ →
        (-625*(max 0 (-γ))^2/(π^4*(msB Q)^3))*massNorm (msWave Q φ ξ) ≤ msForm Q γ φ ξ) ∧
      (Q.m ∉ Icc (1/α) α → ∀ target : ℝ, ∃ φ ξ, MSDomain φ ξ ∧
        massNorm (msWave Q φ ξ) = 1 ∧ msForm Q γ φ ξ < target) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  exact ⟨α,h,hu,hl,hr,fun Q γ => ⟨ms_stability_iff h Q γ,fun hm => ms_lower h hm γ,
    fun hm => ms_unbounded h hm γ⟩⟩

end
end Stability
