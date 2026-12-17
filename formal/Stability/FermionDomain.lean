import Stability.DataQuadratic

/-! The initial domain in the space of equivalence classes is dense,
because symmetry-preserving momentum cutoffs of free waves belong to it. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

lemma admissible_wave {P : LabPoint} {x : FermionSpace} {φ : Wave} {u : LabCharge}
    (he : waveOf x =ᵐ[volume] φ) (h : Admissible P φ u) : Admissible P (waveOf x) u :=
  admissible_congr he.symm EventuallyEq.rfl (wave_measurable x) h.charge.measurable h

def fermionDomain (P : LabPoint) : Submodule ℂ FermionSpace where
  carrier := {x | ∃ u, Admissible P (waveOf x) u}
  zero_mem' := ⟨0,admissible_wave wave_zero (admissible_zero P)⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,admissible_wave (wave_add x y) (admissible_add hu hv)⟩
  smul_mem' := by
    rintro a x ⟨u,hu⟩
    exact ⟨_,admissible_wave (wave_smul a x) (admissible_smul a hu)⟩

lemma fermion_domain_def (P : LabPoint) (x : FermionSpace) :
    x ∈ fermionDomain P ↔ ∃ u, Admissible P (waveOf x) u := Iff.rfl

lemma fermion_domain_shift {P R : LabPoint} (ha : R.a = P.a) :
    fermionDomain R = fermionDomain P := by
  ext x
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,(full_shift ha.symm hu 0).1⟩
  rintro ⟨u,hu⟩
  exact ⟨u,(full_shift ha hu 0).1⟩

def waveCut (φ : Wave) (n : ℕ) : Wave :=
  {p | waveWeight p < n}.indicator φ

lemma cut_fermionic {φ : Wave} (hf : AEFermionic φ) (n : ℕ) :
    AEFermionic (waveCut φ n) := by
  constructor
  · filter_upwards [hf.1] with p hp
    have he : waveWeight (heavySwap p) = waveWeight p := by
      dsimp only [waveWeight,heavySwap,Prod.map,Prod.swap,id]
      ring
    by_cases h : waveWeight p < n <;> simp [waveCut,Set.indicator,hp,he,h]
  filter_upwards [hf.2] with p hp
  have he : waveWeight (lightSwap p) = waveWeight p := by
    dsimp only [waveWeight,lightSwap,Prod.map,Prod.swap,id]
    ring
  by_cases h : waveWeight p < n <;> simp [waveCut,Set.indicator,hp,he,h]

lemma wave_cut_admissible (P : LabPoint) {φ : Lab → ℂ} (hm : Measurable φ)
    (hi : Integrable (fun p => ‖φ p‖^2)) (n : ℕ) :
    Admissible P (waveCut φ n) 0 := by
  have hw : Measurable waveWeight := by unfold waveWeight; fun_prop
  have ht : Measurable (waveCut φ n) := hm.indicator (measurableSet_lt hw measurable_const)
  apply admissible_free P ht
  apply (hi.const_mul (n:ℝ)).mono' ((hw.mul (ht.norm.pow_const 2)).aestronglyMeasurable)
  filter_upwards with p
  have hp : 0 ≤ waveWeight p := by unfold waveWeight; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : waveWeight p < n
  · simpa only [waveCut,Set.indicator,mem_setOf_eq,if_pos h] using
      mul_le_mul_of_nonneg_right h.le (sq_nonneg ‖φ p‖)
  simp only [waveCut,Set.indicator,mem_setOf_eq,if_neg h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero]
  positivity

theorem wave_cut_tendsto {φ : Lab → ℂ} (hm : Measurable φ)
    (hi : Integrable (fun p => ‖φ p‖^2)) :
    Tendsto (fun n => massNorm (waveCut φ n-φ)) atTop (𝓝 0) := by
  unfold massNorm
  apply integral_tail_zero hi
  · intro n
    have hw : Measurable waveWeight := by unfold waveWeight; fun_prop
    have hs : MeasurableSet {p | waveWeight p < n} := measurableSet_lt hw measurable_const
    apply L2_sub (u:=waveCut φ n) (hm.indicator hs) hm _ hi
    apply (hi.indicator hs).congr
    filter_upwards with p
    by_cases hp : waveWeight p < n <;> simp [waveCut,Set.indicator,hp]
  · intro n p
    by_cases h : waveWeight p < n <;> simp [waveCut,Set.indicator,h]
  intro p
  obtain ⟨N,hN⟩ := exists_nat_gt (waveWeight p)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : waveWeight p < n := hN.trans_le (by exact_mod_cast hn)
  simp [waveCut,Set.indicator,hh]

theorem fermion_domain_dense (P : LabPoint) : Dense (fermionDomain P : Set FermionSpace) := by
  intro x
  have ha := wave_cut_admissible P (wave_measurable x) (wave_integrable x)
  have he (n : ℕ) := as_fermion (cut_fermionic (wave_fermionic x) n)
    (ha n).measurable (ha n).finite
  choose u hu using he
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨u,fun n => ⟨0,admissible_wave (hu n) (ha n)⟩,fermion_limit_iff.mpr ?_⟩
  apply (wave_cut_tendsto (wave_measurable x) (wave_integrable x)).congr
  intro n
  exact norm_congr_ae ((hu n).symm.sub EventuallyEq.rfl)

end
end Stability
