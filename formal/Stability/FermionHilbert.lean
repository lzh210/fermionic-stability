import Stability.ParticleClosable

/-! The physical Hilbert space is the closed subspace of complex
particle L² on which both same-species exchanges act by minus one. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def swapSum {σ : Lab → Lab} (hσ : MeasurePreserving σ volume volume) :
    SquareSpace Lab →L[ℂ] SquareSpace Lab :=
  (Lp.compMeasurePreservingₗᵢ ℂ σ hσ).toContinuousLinearMap + ContinuousLinearMap.id ℂ _

def fermionSub : Submodule ℂ (SquareSpace Lab) :=
  LinearMap.ker (swapSum preserving_heavy) ⊓ LinearMap.ker (swapSum preserving_light)

abbrev FermionSpace := ↥fermionSub

theorem fermion_closed : IsClosed (fermionSub : Set (SquareSpace Lab)) :=
  (ContinuousLinearMap.isClosed_ker (swapSum preserving_heavy)).inter
    (ContinuousLinearMap.isClosed_ker (swapSum preserving_light))

instance fermionComplete : CompleteSpace FermionSpace :=
  @IsClosed.completeSpace_coe _ _ _ _ fermion_closed

lemma mem_swap_kernel {σ : Lab → Lab} (hσ : MeasurePreserving σ volume volume)
    (f : SquareSpace Lab) :
    f ∈ LinearMap.ker (swapSum hσ) ↔ ∀ᵐ x, f (σ x) = -f x := by
  change Lp.compMeasurePreserving σ hσ f + f = 0 ↔ _
  rw [add_eq_zero_iff_eq_neg]
  have he := Lp.coeFn_compMeasurePreserving f hσ
  have hn := Lp.coeFn_neg f
  constructor
  · intro h
    rw [h] at he
    exact he.symm.trans hn
  intro h
  exact Lp.ext (he.trans ((show (fun x => f (σ x)) =ᵐ[volume] -(fun x => f x) from h).trans hn.symm))

lemma mem_fermion_iff (f : SquareSpace Lab) :
    f ∈ fermionSub ↔ AEFermionic (fun x => f x) :=
  and_congr (mem_swap_kernel preserving_heavy f) (mem_swap_kernel preserving_light f)

def waveOf (x : FermionSpace) : Wave := fun p => x.val p

lemma wave_fermionic (x : FermionSpace) : AEFermionic (waveOf x) :=
  (mem_fermion_iff x.val).mp x.property

lemma wave_measurable (x : FermionSpace) : Measurable (waveOf x) :=
  (Lp.stronglyMeasurable x.val).measurable

lemma wave_integrable (x : FermionSpace) : Integrable (fun p => ‖waveOf x p‖^2) :=
  class_integrable x.val

theorem wave_norm (x : FermionSpace) : ‖x‖^2 = massNorm (waveOf x) := class_sq x.val

lemma wave_zero : waveOf 0 =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 (volume : Measure Lab)

lemma wave_add (x y : FermionSpace) : waveOf (x+y) =ᵐ[volume] waveOf x + waveOf y :=
  Lp.coeFn_add x.val y.val

lemma wave_sub (x y : FermionSpace) : waveOf (x-y) =ᵐ[volume] waveOf x - waveOf y :=
  Lp.coeFn_sub x.val y.val

lemma wave_smul (a : ℂ) (x : FermionSpace) : waveOf (a • x) =ᵐ[volume] a • waveOf x :=
  Lp.coeFn_smul a x.val

lemma wave_dist (x y : FermionSpace) : dist x y ^ 2 = massNorm (waveOf x-waveOf y) := by
  rw [dist_eq_norm,wave_norm,norm_congr_ae (wave_sub x y)]

lemma wave_congr_ae {φ ψ : Wave} (h : ψ =ᵐ[volume] φ) (hφ : AEFermionic φ) :
    AEFermionic ψ := by
  constructor
  · filter_upwards [h,preserving_heavy.quasiMeasurePreserving.ae h,hφ.1] with x hx hy hz
    rw [hx,hy,hz]
  filter_upwards [h,preserving_light.quasiMeasurePreserving.ae h,hφ.2] with x hx hy hz
  rw [hx,hy,hz]

lemma as_fermion {φ : Lab → ℂ} (hf : AEFermionic φ) (hm : Measurable φ)
    (hi : Integrable (fun x => ‖φ x‖^2)) :
    ∃ x : FermionSpace, waveOf x =ᵐ[volume] φ := by
  have h := mass_mem hm hi
  have hk := wave_congr_ae h.coeFn_toLp hf
  exact ⟨⟨h.toLp φ,(mem_fermion_iff _).mpr hk⟩,h.coeFn_toLp⟩

theorem wave_ext {x y : FermionSpace} (h : waveOf x =ᵐ[volume] waveOf y) : x = y :=
  Subtype.ext (Lp.ext h)

lemma fermion_limit_iff {u : ℕ → FermionSpace} {x : FermionSpace} :
    Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun n => massNorm (waveOf (u n) - waveOf x)) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [← wave_dist]
  constructor
  · intro h
    simpa using h.pow 2
  intro h
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using h.sqrt

end
end Stability
