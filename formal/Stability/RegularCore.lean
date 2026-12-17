import Stability.FormSubset
import Stability.PureCollapse
import Stability.ClosedEnergy

/-! Membership with a regular Fourier momentum cutoff is a form core at any fixed positive shift. The convergence holds while preserving the charge. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


variable {P : LabPoint} {φ τ : Lab → ℂ} {ξ : LabCharge} {x y : FermionSpace}
    {Q : MSPoint} {C : Wave → LabCharge → Prop}

def FourierCut (φ : Wave) : Prop := ∃ R : ℝ, ∀ p, R ≤ waveWeight p → φ p=0

def MSClass (Q : MSPoint) (C : Wave → LabCharge → Prop) : Set FermionSpace :=
  {x | ∃ φ ξ, C φ ξ ∧ waveOf x =ᵐ[volume] msWave Q φ ξ}

lemma fourier_cut_wave (φ : Wave) (n : ℕ) : FourierCut (waveCut φ n) := by
  refine ⟨n,fun p hp => ?_⟩
  simp [waveCut,Set.indicator,not_lt.mpr hp]

lemma ms_cut (h : MSDomain φ ξ) (P : LabPoint) (n : ℕ) : MSDomain (waveCut φ n) ξ := by
  have ha := wave_cut_admissible P h.measurable (wave_L2 h.measurable h.regular) n
  refine ⟨cut_fermionic h.fermionic n,ha.measurable,(wave_H1_iff P ha.measurable).mpr ?_,h.charge⟩
  simpa only [fullDensity,regularPart,singular_zero,sub_zero] using ha.regular

lemma ms_regular_cost (ν : ℝ) (h : MSDomain φ ξ) (k : MSDomain τ ξ)
    (hx : waveOf x =ᵐ[volume] msWave Q φ ξ)
    (hy : waveOf y =ᵐ[volume] msWave Q τ ξ) :
    particleCost (msLab Q) ν (x-y) = regularCost (controlPoint (msLab Q) ν) (φ-τ) := by
  have hh := admissible_sub (ms_admissible Q h) (ms_admissible Q k)
  have he := (wave_sub x y).trans (hx.sub hy)
  rw [msWave,msWave,add_sub_add_right_eq_sub,sub_self] at hh
  rw [msWave,msWave,add_sub_add_right_eq_sub] at he
  rw [particle_eval ν he hh,form_energy_eq (x:=(φ-τ,0)) ν hh]
  simp only [regularPart,singular_zero,sub_zero,lab_T_ae_zero _ (u:=0) EventuallyEq.rfl]
  simp [massNorm]

theorem regular_cut_tendsto (P : LabPoint) (h : MSDomain φ ξ) :
    Tendsto (fun n => regularCost P (waveCut φ n-φ)) atTop (𝓝 0) := by
  have hi : Integrable (fun x => ‖weightedWave P φ x‖^2) := by
    simp only [weighted_wave_sq]
    exact (wave_H1_iff P h.measurable).mp h.regular
  apply (wave_cut_tendsto (weight_measurable P h.measurable) hi).congr
  intro n
  have he : weightedWave P (waveCut φ n) = waveCut (weightedWave P φ) n := by
    funext p
    by_cases hh : waveWeight p < n <;> simp [weightedWave,waveCut,Set.indicator,hh]
  rw [regular_mass,weight_sub_wave,he]

theorem ms_approx_core {ν : ℝ} (h : Stable (msLab Q) ν)
    (h₀ : ∀ φ ξ, MSDomain φ ξ → FourierCut φ → C φ ξ)
    (h₁ : ∀ φ ξ, C φ ξ → MSDomain φ ξ) :
    ApproximatingCore (particleCore h) (MSClass Q C) := by
  constructor
  · rintro x ⟨φ,ξ,hc,hx⟩
    exact ⟨_,admissible_wave hx (ms_admissible Q (h₁ _ _ hc))⟩
  rintro x ⟨u,hu⟩
  obtain ⟨φ,ξ,hd,he,_⟩ := ms_surjective Q (wave_fermionic x) hu
  have hc := ms_cut hd (msLab Q)
  have ha (n) := ms_admissible Q (hc n)
  choose y hy using fun n => as_fermion (ms_fermionic Q (hc n)) (ha n).measurable (ha n).finite
  refine ⟨y,fun n => ⟨_,_,h₀ _ _ (hc n) (fourier_cut_wave _ _),hy n⟩,?_⟩
  apply (regular_cut_tendsto (controlPoint (msLab Q) ν) hd).congr
  exact fun n => (ms_regular_cost ν (hc n) hd (hy n) (EventuallyEq.of_eq he.symm)).symm

theorem ms_core_closed_iff {ν : ℝ} (h : Stable (msLab Q) ν)
    (h₀ : ∀ φ ξ, MSDomain φ ξ → FourierCut φ → C φ ξ)
    (h₁ : ∀ φ ξ, C φ ξ → MSDomain φ ξ) (x : FermionSpace) (e : ℝ) :
    ClosedEnergy (msLab Q) ν x e ↔
    ∃ y : ℕ → FermionSpace, (∀ n, y n ∈ MSClass Q C) ∧ Tendsto y atTop (𝓝 x) ∧
      EnergyCauchy (particleCost (msLab Q) ν) y ∧
      Tendsto (fun n => particleCost (msLab Q) ν (y n)) atTop
        (𝓝 (e+controlShift ν*‖x‖^2)) :=
  (subset_limit_iff _ _ (ms_approx_core h h₀ h₁) _ _).symm


lemma ms_particle_eval (γ : ℝ) (h : MSDomain φ ξ)
    (hx : waveOf x =ᵐ[volume] msWave Q φ ξ) :
    particleCost (msLab Q) (msCoupling Q γ) x = msB Q*msForm Q γ φ ξ+
      controlShift (msCoupling Q γ)*‖x‖^2 := by
  rw [particle_eval _ hx (ms_admissible Q h),wave_norm,norm_congr_ae hx,formEnergy]
  rw [ms_form_scale _ _ _ h.charge]

theorem ms_core_bound (Q : MSPoint) (γ b : ℝ)
    (h₀ : ∀ φ ξ, MSDomain φ ξ → FourierCut φ → C φ ξ)
    (h₁ : ∀ φ ξ, C φ ξ → MSDomain φ ξ) :
    (∀ φ ξ, C φ ξ → b*massNorm (msWave Q φ ξ) ≤ msForm Q γ φ ξ) ↔ MSBound Q γ b := by
  refine ⟨?_,fun h φ ξ hh => h _ _ (h₁ φ ξ hh)⟩
  intro hb
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  have hm := (ms_restricted_iff hα Q γ (C:=C)
    (fun ξ hi => h₀ _ _ (ms_pure_domain hi) ⟨0,by simp⟩) h₁).mp ⟨b,hb⟩
  let ν := msCoupling Q γ
  have hs := (sharp_threshold hα (msLab Q) ν).1.mpr ((ms_ratio_iff _ hα.1).mpr hm)
  apply (ms_bound_iff Q γ _).mpr
  apply (particle_bound_iff _ _ _).mp
  intro x hx
  have he := form_limit_extends (particleCore hs) (x:=x) hx
  obtain ⟨y,hy,ht,_,hl⟩ :=
    (subset_limit_iff _ _ (ms_approx_core hs h₀ h₁) _ _).mpr he
  apply le_of_tendsto_of_tendsto ((ht.norm.pow 2).const_mul (msB Q*b+controlShift ν)) hl
  filter_upwards with n
  obtain ⟨φ,ξ,hc,hw⟩ := hy n
  change _ ≤ particleCost (msLab Q) (msCoupling Q γ) (y n)
  rw [ms_particle_eval γ (h₁ _ _ hc) hw,add_mul,wave_norm,norm_congr_ae hw,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hb _ _ hc) (ms_B_pos Q).le) _


end
end Stability

