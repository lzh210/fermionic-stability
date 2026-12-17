import Stability.TrioSpace

/-! The initial domain in the space of equivalence classes is dense,
because symmetry-preserving momentum cutoffs of free waves belong to it. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

lemma trio_admissible_wave {P : LabPoint} {x : TrioSpace} {φ : TrioWave} {u : Vector3}
    (he : trioWaveOf x =ᵐ[volume] φ) (h : TrioAdmissible P φ u) : TrioAdmissible P (trioWaveOf x) u :=
  trio_admissible_congr he.symm (trio_wave_measurable x) h

def trioDomain (P : LabPoint) : Submodule ℂ TrioSpace where
  carrier := {x | ∃ u, TrioAdmissible P (trioWaveOf x) u}
  zero_mem' := ⟨0,trio_admissible_wave trio_wave_zero (trio_admissible_zero P)⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,trio_admissible_wave (trio_wave_add x y) (trio_admissible_add hu hv)⟩
  smul_mem' := by
    rintro a x ⟨u,hu⟩
    exact ⟨_,trio_admissible_wave (trio_wave_smul a x) (trio_admissible_smul a hu)⟩

lemma trio_domain_def (P : LabPoint) (x : TrioSpace) :
    x ∈ trioDomain P ↔ ∃ u, TrioAdmissible P (trioWaveOf x) u := Iff.rfl

lemma trio_domain_shift {P R : LabPoint} (ha : R.a = P.a) :
    trioDomain R = trioDomain P := by
  ext x
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,(trio_full_shift ha.symm hu 0).1⟩
  rintro ⟨u,hu⟩
  exact ⟨u,(trio_full_shift ha hu 0).1⟩

def trioWaveCut (φ : TrioWave) (n : ℕ) : TrioWave :=
  {p | trioWaveWeight p < n}.indicator φ

lemma trio_cut_fermionic {φ : TrioWave} (hf : TrioAEFermionic φ) (n : ℕ) :
    TrioAEFermionic (trioWaveCut φ n) := by
  filter_upwards [hf] with p hp
  have he : trioWaveWeight p.swap = trioWaveWeight p := by
    simp only [trioWaveWeight,Prod.swap]
    ring
  by_cases h : trioWaveWeight p < n <;> simp [trioWaveCut,Set.indicator,hp,he,h]

lemma trio_admissible_free (P : LabPoint) {φ : Pair3 → ℂ} (hm : Measurable φ)
    (hi : Integrable (fun p => trioWaveWeight p * ‖φ p‖^2)) : TrioAdmissible P φ 0 := by
  have he := (trio_wave_iff P hm).mp hi
  have hf := (weighted_cost_L2 P.shift (trio_energy_lower P.pos P.small _) hm he).1
  refine ⟨trio_initial_zero,hm,hf,?_⟩
  unfold trioDensity trioRegular
  rw [trio_singular_zero,sub_zero]
  exact he

lemma trio_wave_cut_admissible (P : LabPoint) {φ : Pair3 → ℂ} (hm : Measurable φ)
    (hi : Integrable (fun p => ‖φ p‖^2)) (n : ℕ) :
    TrioAdmissible P (trioWaveCut φ n) 0 := by
  have hw : Measurable trioWaveWeight := by unfold trioWaveWeight; fun_prop
  have ht : Measurable (trioWaveCut φ n) := hm.indicator (measurableSet_lt hw measurable_const)
  apply trio_admissible_free P ht
  apply (hi.const_mul (n:ℝ)).mono' ((hw.mul (ht.norm.pow_const 2)).aestronglyMeasurable)
  filter_upwards with p
  have hp : 0 ≤ trioWaveWeight p := by unfold trioWaveWeight; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : trioWaveWeight p < n
  · simpa only [trioWaveCut,Set.indicator,mem_setOf_eq,if_pos h] using
      mul_le_mul_of_nonneg_right h.le (sq_nonneg ‖φ p‖)
  simp only [trioWaveCut,Set.indicator,mem_setOf_eq,if_neg h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero]
  positivity

theorem trio_wave_cut_tendsto {φ : Pair3 → ℂ} (hm : Measurable φ)
    (hi : Integrable (fun p => ‖φ p‖^2)) :
    Tendsto (fun n => massNorm (trioWaveCut φ n-φ)) atTop (𝓝 0) := by
  unfold massNorm
  apply integral_tail_zero hi
  · intro n
    have hw : Measurable trioWaveWeight := by unfold trioWaveWeight; fun_prop
    have hs : MeasurableSet {p | trioWaveWeight p < n} := measurableSet_lt hw measurable_const
    apply L2_sub (u:=trioWaveCut φ n) (hm.indicator hs) hm _ hi
    apply (hi.indicator hs).congr
    filter_upwards with p
    by_cases hp : trioWaveWeight p < n <;> simp [trioWaveCut,Set.indicator,hp]
  · intro n p
    by_cases h : trioWaveWeight p < n <;> simp [trioWaveCut,Set.indicator,h]
  intro p
  obtain ⟨N,hN⟩ := exists_nat_gt (trioWaveWeight p)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : trioWaveWeight p < n := hN.trans_le (by exact_mod_cast hn)
  simp [trioWaveCut,Set.indicator,hh]

theorem trio_domain_dense (P : LabPoint) : Dense (trioDomain P : Set TrioSpace) := by
  intro x
  have ha := trio_wave_cut_admissible P (trio_wave_measurable x) (trio_wave_integrable x)
  have he (n : ℕ) := as_trio (trio_cut_fermionic (trio_wave_fermionic x) n)
    (ha n).measurable (ha n).finite
  choose u hu using he
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨u,fun n => ⟨0,trio_admissible_wave (hu n) (ha n)⟩,trio_space_limit_iff.mpr ?_⟩
  apply (trio_wave_cut_tendsto (trio_wave_measurable x) (trio_wave_integrable x)).congr
  intro n
  exact norm_congr_ae ((hu n).symm.sub EventuallyEq.rfl)

end
end Stability
