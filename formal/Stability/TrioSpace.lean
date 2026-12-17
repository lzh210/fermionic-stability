import Stability.TrioClosable

/-! The antisymmetric subspace of trimer L² and the use of pointwise
or almost-everywhere exchange symmetry in lower bounds. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 630000

lemma trio_preserving : MeasurePreserving (Prod.swap : Pair3 → Pair3) volume volume :=
  Measure.measurePreserving_swap

def trioSwapSum : SquareSpace Pair3 →L[ℂ] SquareSpace Pair3 :=
  (Lp.compMeasurePreservingₗᵢ ℂ Prod.swap trio_preserving).toContinuousLinearMap +
    ContinuousLinearMap.id ℂ _

def trioSub : Submodule ℂ (SquareSpace Pair3) := LinearMap.ker trioSwapSum
abbrev TrioSpace := ↥trioSub

theorem trio_sub_closed : IsClosed (trioSub : Set (SquareSpace Pair3)) :=
  ContinuousLinearMap.isClosed_ker trioSwapSum

instance trioComplete : CompleteSpace TrioSpace :=
  @IsClosed.completeSpace_coe _ _ _ _ trio_sub_closed

lemma mem_trio_iff (f : SquareSpace Pair3) :
    f ∈ trioSub ↔ TrioAEFermionic (fun x => f x) := by
  change Lp.compMeasurePreserving Prod.swap trio_preserving f + f = 0 ↔ _
  rw [add_eq_zero_iff_eq_neg]
  have he := Lp.coeFn_compMeasurePreserving f trio_preserving
  have hn := Lp.coeFn_neg f
  constructor
  · intro h
    rw [h] at he
    exact he.symm.trans hn
  intro h
  exact Lp.ext (he.trans ((show (fun x => f x.swap) =ᵐ[volume] -(fun x => f x) from h).trans hn.symm))

def trioWaveOf (x : TrioSpace) : TrioWave := fun p => x.val p

lemma trio_wave_fermionic (x : TrioSpace) : TrioAEFermionic (trioWaveOf x) :=
  (mem_trio_iff x.val).mp x.property

lemma trio_wave_measurable (x : TrioSpace) : Measurable (trioWaveOf x) :=
  (Lp.stronglyMeasurable x.val).measurable

lemma trio_wave_integrable (x : TrioSpace) : Integrable (fun p => ‖trioWaveOf x p‖^2) :=
  class_integrable x.val

lemma trio_wave_norm (x : TrioSpace) : ‖x‖^2 = massNorm (trioWaveOf x) := class_sq x.val

lemma trio_wave_zero : trioWaveOf 0 =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 (volume : Measure Pair3)

lemma trio_wave_add (x y : TrioSpace) :
    trioWaveOf (x+y) =ᵐ[volume] trioWaveOf x + trioWaveOf y :=
  Lp.coeFn_add x.val y.val

lemma trio_wave_sub (x y : TrioSpace) :
    trioWaveOf (x-y) =ᵐ[volume] trioWaveOf x - trioWaveOf y :=
  Lp.coeFn_sub x.val y.val

lemma trio_wave_smul (a : ℂ) (x : TrioSpace) : trioWaveOf (a • x) =ᵐ[volume] a • trioWaveOf x :=
  Lp.coeFn_smul a x.val

lemma trio_wave_dist (x y : TrioSpace) : dist x y ^ 2 = massNorm (trioWaveOf x-trioWaveOf y) := by
  rw [dist_eq_norm,trio_wave_norm,norm_congr_ae (trio_wave_sub x y)]

lemma trio_ae {φ : TrioWave} (h : TrioFermionic φ) : TrioAEFermionic φ := Eventually.of_forall h

lemma as_trio {φ : Pair3 → ℂ} (hf : TrioAEFermionic φ) (hm : Measurable φ)
    (hi : Integrable (fun x => ‖φ x‖^2)) :
    ∃ x : TrioSpace, trioWaveOf x =ᵐ[volume] φ := by
  have h := mass_mem hm hi
  have hk : TrioAEFermionic (fun x => h.toLp φ x) := by
    have he := h.coeFn_toLp
    filter_upwards [he,trio_preserving.quasiMeasurePreserving.ae he,hf] with x hx hy hz
    rw [hx,hy,hz]
  exact ⟨⟨h.toLp φ,(mem_trio_iff _).mpr hk⟩,h.coeFn_toLp⟩

lemma trio_space_limit_iff {u : ℕ → TrioSpace} {x : TrioSpace} :
    Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun n => massNorm (trioWaveOf (u n) - trioWaveOf x)) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [← trio_wave_dist]
  constructor
  · intro h
    simpa using h.pow 2
  intro h
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using h.sqrt

theorem trio_bound_ae {P : LabPoint} {ν b : ℝ} (h : TrioBound P ν b)
    {φ : Pair3 → ℂ} {u : Vector3} (hf : TrioAEFermionic φ) (ha : TrioAdmissible P φ u) :
    b*massNorm φ ≤ trioForm P ν φ u := by
  let ψ : Pair3 → ℂ := fun p => (φ p-φ p.swap)/2
  have hm : Measurable ψ := (ha.measurable.sub
    (ha.measurable.comp trio_preserving.measurable)).div_const _
  have he : φ =ᵐ[volume] ψ := by
    filter_upwards [hf] with p hp
    dsimp only [ψ]
    rw [hp]
    ring
  have hs : TrioFermionic ψ := by
    intro p
    simp only [ψ,Prod.swap_swap]
    ring
  have hk := trio_admissible_congr he hm ha
  rw [norm_congr_ae he,trio_full_unique ν ha hk he]
  exact h ψ u hs hk

end
end Stability

