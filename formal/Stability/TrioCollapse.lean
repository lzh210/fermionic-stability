import Stability.TrioDilation

/-! The charge direction from TrioDilation yields normalized particle
waves of arbitrarily negative energy for any fixed coupling and shift. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

variable {P : LabPoint} {u v : Momentum → ℂ}

lemma trio_initial_cmul (z : ℂ) (hu : TrioInitial u) : TrioInitial (z • u) := by
  refine ⟨(measurable_const (a:=z)).smul hu.1,?_⟩
  apply (hu.2.const_mul (‖z‖^2)).congr
  filter_upwards with x
  rw [Pi.smul_apply,norm_smul,mul_pow]
  ring

lemma trio_singular_cmul (P : LabPoint) (u : Vector3) (z : ℂ) :
    trioSingular P (z • u) = z • trioSingular P u := by
  funext p
  simp only [trioSingular,trioJump,Pi.smul_apply,← smul_sub]
  rw [smul_comm]

lemma trio_mixed_cmul (K : Pair3 → ℝ) (u : Vector3) (z : ℂ) (p : Pair3) :
    mixedPair K (z • u) (z • u) p = ‖z‖^2 * mixedPair K u u p := by
  simp only [mixedPair,Pi.smul_apply,smul_eq_mul,map_mul,
    show z * u p.1 * (conj z * conj (u p.2)) =
      conj z * z * (u p.1 * conj (u p.2)) by ring,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]
  ring

lemma trio_physical_rep (P : LabPoint) (hu : TrioInitial u) :
    Integrable (mixedPair (physicalSingle P.a P.μ) u u) ∧
    physicalValue P.a P.μ u = ∫ p, mixedPair (physicalSingle P.a P.μ) u u p :=
  form_mixed (physical_absolute P.pos P.small P.shift.le (trio_initial_iff.mp hu).1)

theorem trio_T_cmul (P : LabPoint) (hu : TrioInitial u) (z : ℂ) :
    trioT P.a P.μ (z • u) = ‖z‖^2 * trioT P.a P.μ u := by
  have hd (x : Momentum) : singleD P.a P.μ x * ‖(z • u) x‖^2 =
      ‖z‖^2 * (singleD P.a P.μ x * ‖u x‖^2) := by
    rw [Pi.smul_apply,norm_smul,mul_pow]; ring
  rw [trioT,trioT,(trio_physical_rep P (trio_initial_cmul z hu)).2,(trio_physical_rep P hu).2]
  simp only [singleCost,hd,trio_mixed_cmul,integral_const_mul]
  ring

theorem trio_T_congr (P : LabPoint) (h : u =ᵐ[volume] v) :
    trioT P.a P.μ u = trioT P.a P.μ v := by
  have hd : singleCost (singleD P.a P.μ) u = singleCost (singleD P.a P.μ) v := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  have he : kernelForm (physicalSingle P.a P.μ) u =ᵐ[volume.prod volume]
      kernelForm (physicalSingle P.a P.μ) v := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with p hx hy
    rw [kernelForm,kernelForm,hx,hy]
  rw [trioT,trioT,hd,physicalValue,physicalValue,formValue,formValue,integral_congr_ae he]

lemma trio_T_zero (P : LabPoint) : trioT P.a P.μ 0 = 0 := by
  simp [trioT,singleCost,physicalValue,formValue,kernelForm]

lemma trio_nonzero {ν : ℝ} (hu : TrioInitial u) (h : trioT P.a P.μ u + ν*massNorm u < 0) :
    0 < massNorm (trioSingular P u) := by
  refine (mass_norm_nonneg _).lt_of_ne fun he => ?_
  have hz := mass_norm_zero (trio_singular_admissible P hu).finite he.symm
  have hi := (trio_initial_iff.mp hu).2
  have hu0 : u =ᵐ[volume] 0 := by
    apply trio_singular_unique (P:=P) hi
    apply (integrable_zero Pair3 ℝ volume).congr
    filter_upwards [hz] with p hp
    simp [hp]
  have hm : massNorm u = 0 := by
    rw [massNorm,integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi]
    filter_upwards [hu0] with x hx
    simp [hx]
  rw [trio_T_congr P hu0,trio_T_zero,hm] at h
  simp at h

theorem trio_normalize {ν : ℝ} (hu : TrioInitial u) (hn : trioT P.a P.μ u + ν*massNorm u < 0) :
    ∃ v : Momentum → ℂ, TrioInitial v ∧ trioT P.a P.μ v + ν*massNorm v < 0 ∧
      massNorm (trioSingular P v) = 1 := by
  have hp := trio_nonzero hu hn
  let c := (√(massNorm (trioSingular P u)))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hm {X : Type} [MeasureSpace X] (v : X → ℂ) :
      massNorm ((c:ℂ) • v) = c^2*massNorm v := by
    simp only [massNorm,Pi.smul_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,integral_const_mul]
  refine ⟨(c:ℂ) • u,trio_initial_cmul _ hu,?_,?_⟩
  · rw [trio_T_cmul P hu,hm,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith only [mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hn]
  rw [trio_singular_cmul,hm]
  unfold c
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem trio_collapse {α : ℝ} (h : CriticalRatio α) (P : LabPoint) (hr : α < P.a/(1-P.a))
    (ν : ℝ) : TrioUnbounded P ν := by
  intro target
  let R := withShift P (|target|+1) (by positivity)
  obtain ⟨u,hu,hn⟩ := trio_negative_charge h R hr ν
  obtain ⟨v,hv,ht,hm⟩ := trio_normalize (P:=R) hu hn
  obtain ⟨ha,hf⟩ := trio_full_shift (P:=R) (R:=P) rfl (trio_singular_admissible R hv) ν
  refine ⟨trioSingular R v,v,trio_singular_fermionic _ _,ha,hm,?_⟩
  rw [hf,trio_singular_form,hm]
  have hR : R.μ = |target|+1 := rfl
  linarith only [hR,neg_le_abs target,mul_neg_of_pos_of_neg
    (by positivity : 0 < 4*π^2) ht]

theorem trio_not_stable {ν : ℝ} (ho : TrioUnbounded P ν) : ¬TrioStable P ν := by
  rintro ⟨C,hC⟩
  obtain ⟨ψ,u,hψ,hu,hn,hf⟩ := ho C
  have hh := hC ψ u hψ hu
  rw [hn,mul_one] at hh
  exact hf.not_ge hh

theorem trio_threshold {α : ℝ} (h : CriticalRatio α) (P : LabPoint) (ν : ℝ) :
    (TrioStable P ν ↔ P.a/(1-P.a) ≤ α) ∧
    (P.a/(1-P.a) ≤ α → TrioBound P ν (-64*(max 0 (-ν))^2)) ∧
    (α < P.a/(1-P.a) → TrioUnbounded P ν) := by
  have hb (hr : P.a/(1-P.a) ≤ α) : TrioBound P ν (-64*(max 0 (-ν))^2) :=
    fun _ _ _ hu => trio_full_lower h hr hu ν
  exact ⟨⟨fun hs => le_of_not_gt fun ht => trio_not_stable (trio_collapse h P ht ν) hs,
    fun hr => ⟨_,hb hr⟩⟩,hb,fun ht => trio_collapse h P ht ν⟩

end
end Stability

