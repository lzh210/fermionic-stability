import Stability.MSCost

/-! Equivalence between completion using the original data and the closure in the rescaled laboratory space. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


structure MSCore (C : Wave → LabCharge → Prop) : Prop where
  cut : ∀ φ ξ, MSDomain φ ξ → FourierCut φ → C φ ξ
  basic : ∀ φ ξ, C φ ξ → MSDomain φ ξ

lemma ms_full_core : MSCore MSDomain := ⟨fun _ _ h _ => h,fun _ _ h => h⟩

lemma ms_weighted_core {W : Lab → ℝ} (h : RegularWeight W) : MSCore (MSWeighted W) :=
  ⟨ms_cut_weighted h,weighted_to_ms h⟩

variable {Q : MSPoint} {γ : ℝ} {C : Wave → LabCharge → Prop}

lemma ms_normal_stable (h : MSStable Q γ) :
    Stable (msLab Q) (msCoupling Q γ) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨_,(ms_bound_iff _ _ _).mp hb⟩

theorem ms_completion_iff (h : MSStable Q γ) (hc : MSCore C) (x : FermionSpace) (c : ℝ) :
    MSCompletion Q γ C x c ↔ ParticleLimit (msLab Q) (msCoupling Q γ) x (msB Q*c) := by
  let q := particleCore (ms_normal_stable h)
  let ν := msCoupling Q γ
  change _ ↔ FormLimit q x _
  rw [← subset_limit_iff _ _ (ms_approx_core (ms_normal_stable h) hc.cut hc.basic)]
  constructor
  · rintro ⟨y,φ,ξ,hd,ht,hs,hl⟩
    have hu := fun n => hc.basic _ _ (hd n).1
    have hv := fun n => (hd n).2
    exact ⟨y,fun n => ⟨_,_,hd n⟩,ht,(ms_cauchy_iff γ hu hv).mp hs,
      (hl.const_mul (msB Q)).congr fun n => (ms_cost_scale γ (hu n) (hv n)).symm⟩
  rintro ⟨y,hy,ht,hs,hl⟩
  change ∀ n, ∃ φ ξ, C φ ξ ∧ waveOf (y n) =ᵐ[volume] msWave Q φ ξ at hy
  choose φ ξ hd he using hy
  have hu := fun n => hc.basic _ _ (hd n)
  refine ⟨y,φ,ξ,fun n => ⟨hd n,he n⟩,ht,(ms_cauchy_iff γ hu he).mpr hs,?_⟩
  have hv : Tendsto (fun n => particleCost (msLab Q) ν (y n)) atTop (𝓝 (msB Q*c)) := hl
  have hp := (ms_B_pos Q).ne'
  have hk := hv.div_const (msB Q)
  rw [mul_div_cancel_left₀ _ hp] at hk
  apply hk.congr
  intro n
  rw [show ν=msCoupling Q γ from rfl,ms_cost_scale γ (hu n) (he n),mul_div_cancel_left₀ _ hp]

def MSClosed (Q : MSPoint) (γ : ℝ) (C : Wave → LabCharge → Prop)
    (x : FermionSpace) (e : ℝ) :=
  MSCompletion Q γ C x (e+msShift Q γ*‖x‖^2)

theorem ms_closed_scale (h : MSStable Q γ) (hc : MSCore C) (x : FermionSpace) (e : ℝ) :
    MSClosed Q γ C x e ↔ ClosedEnergy (msLab Q) (msCoupling Q γ) x (msB Q*e) := by
  rw [MSClosed,ms_completion_iff h hc,mul_add,← mul_assoc (msB Q) (msShift _ _),ms_shift_scale]
  rfl

theorem ms_domain_equivalence (h : MSStable Q γ) (hc : MSCore C) :
    MSClosed Q γ C = MSClosed Q γ MSDomain := by
  funext x e
  exact propext ((ms_closed_scale h hc x e).trans (ms_closed_scale h ms_full_core x e).symm)

theorem ms_closed_shift {R : MSPoint} (ha : R.m=Q.m)
    (h : MSStable Q γ) (k : MSStable R γ) (hc : MSCore C) :
    MSClosed Q γ C = MSClosed R γ C := by
  have h₁ : (msLab R).a=(msLab Q).a := by simp [msLab,ha]
  have h₂ : msB R=msB Q := by simp [msB,ha]
  have h₃ : msCoupling R γ=msCoupling Q γ := by simp [msCoupling,h₂]
  funext x e
  apply propext
  rw [ms_closed_scale h hc,ms_closed_scale k hc,h₃,h₂,ClosedEnergy,ClosedEnergy,
    particle_limit_shift h₁]

end
end Stability

