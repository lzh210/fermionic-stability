import Stability.ProductRegular

/-! Energy and completion in the original mass and coupling convention. The regular and charge data are retained explicitly along the approximating sequence. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


def msShift (Q : MSPoint) (γ : ℝ) := controlShift (msCoupling Q γ) / msB Q

def msCost (Q : MSPoint) (γ : ℝ) (φ : Wave) (ξ : LabCharge) :=
  msForm Q γ φ ξ + msShift Q γ*massNorm (msWave Q φ ξ)

def MSCauchy (Q : MSPoint) (γ : ℝ) (φ : ℕ → Wave) (ξ : ℕ → LabCharge) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
    msCost Q γ (φ n-φ m) (ξ n-ξ m) < ε

def MSCompletion (Q : MSPoint) (γ : ℝ) (C : Wave → LabCharge → Prop)
    (x : FermionSpace) (c : ℝ) : Prop :=
  ∃ (y : ℕ → FermionSpace) (φ : ℕ → Wave) (ξ : ℕ → LabCharge),
    (∀ n, C (φ n) (ξ n) ∧ waveOf (y n) =ᵐ[volume] msWave Q (φ n) (ξ n)) ∧
    Tendsto y atTop (𝓝 x) ∧ MSCauchy Q γ φ ξ ∧
    Tendsto (fun n => msCost Q γ (φ n) (ξ n)) atTop (𝓝 c)

variable {Q : MSPoint} {γ : ℝ} {x y : FermionSpace} {φ ψ : Wave} {ξ ζ : LabCharge}

lemma ms_shift_scale (Q : MSPoint) (γ : ℝ) :
    msB Q*msShift Q γ = controlShift (msCoupling Q γ) :=
  mul_div_cancel₀ _ (ms_B_pos Q).ne'

lemma ms_cost_scale (γ : ℝ) (h : MSDomain φ ξ) (hx : waveOf x =ᵐ[volume] msWave Q φ ξ) :
    particleCost (msLab Q) (msCoupling Q γ) x = msB Q*msCost Q γ φ ξ := by
  rw [ms_particle_eval γ h hx,msCost,mul_add,← mul_assoc (msB Q) (msShift _ _),ms_shift_scale,
    wave_norm,norm_congr_ae hx]

lemma ms_domain_sub (h : MSDomain φ ξ) (k : MSDomain ψ ζ) : MSDomain (φ-ψ) (ξ-ζ) := by
  have hm : Measurable waveWeight := by unfold waveWeight; fun_prop
  exact ⟨fermionic_sub_ae h.fermionic k.fermionic,h.measurable.sub k.measurable,
    weighted_sub hm (fun _ => by unfold waveWeight; positivity)
      h.measurable k.measurable h.regular k.regular,initial_sub h.charge k.charge⟩

lemma ms_wave_sub (Q : MSPoint) (φ ψ : Wave) (ξ ζ : LabCharge) :
    msWave Q (φ-ψ) (ξ-ζ) = msWave Q φ ξ - msWave Q ψ ζ := by
  funext p
  simp only [msWave,msG,ms11,ms12,ms21,ms22,Pi.add_apply,Pi.sub_apply,smul_add,smul_sub]
  abel

lemma ms_cost_sub (γ : ℝ) (h : MSDomain φ ξ) (k : MSDomain ψ ζ)
    (hx : waveOf x =ᵐ[volume] msWave Q φ ξ) (hy : waveOf y =ᵐ[volume] msWave Q ψ ζ) :
    particleCost (msLab Q) (msCoupling Q γ) (x-y) = msB Q*msCost Q γ (φ-ψ) (ξ-ζ) := by
  apply ms_cost_scale γ (ms_domain_sub h k)
  rw [ms_wave_sub]
  exact (wave_sub _ _).trans (hx.sub hy)

lemma ms_cauchy_iff (γ : ℝ) {u : ℕ → FermionSpace} {φ : ℕ → Wave} {ξ : ℕ → LabCharge}
    (h : ∀ n, MSDomain (φ n) (ξ n)) (he : ∀ n, waveOf (u n) =ᵐ[volume] msWave Q (φ n) (ξ n)) :
    MSCauchy Q γ φ ξ ↔ EnergyCauchy (particleCost (msLab Q) (msCoupling Q γ)) u := by
  have hb := ms_B_pos Q
  constructor
  · intro hc ε hε
    obtain ⟨N,hN⟩ := hc (ε/msB Q) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [ms_cost_sub γ (h n) (h m) (he n) (he m),mul_comm]
    exact (lt_div_iff₀ hb).mp (hN _ hn _ hm)
  intro hc ε hε
  obtain ⟨N,hN⟩ := hc (msB Q*ε) (by positivity)
  refine ⟨N,fun n hn m hm => ?_⟩
  have hh := hN n hn m hm
  rw [ms_cost_sub γ (h n) (h m) (he n) (he m)] at hh
  exact lt_of_mul_lt_mul_left hh hb.le

end
end Stability

