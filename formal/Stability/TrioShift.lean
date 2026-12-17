import Stability.TrioIncrement

/-! Independence of the full trimer form from the auxiliary shift, and
a lower bound uniform up to and including the critical mass. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

variable {P R : LabPoint} {u : Momentum → ℂ} {ψ : Pair3 → ℂ}

lemma trio_singular_measurable (P : LabPoint) (hm : Measurable u) : Measurable (trioSingular P u) := by
  unfold trioSingular trioJump trioEnergy trimerKinetic
  fun_prop

lemma trio_singular_fermionic (P : LabPoint) (u : Vector3) : TrioFermionic (trioSingular P u) := by
  intro p
  rw [trioSingular,trioSingular,trio_energy_swap]
  simp only [trioJump,Prod.swap,← smul_neg,neg_sub]

lemma trio_singular_sq (P : LabPoint) (u : Vector3) (p : Pair3) :
    ‖trioSingular P u p‖^2 = trioGap P.a P.μ P.μ u p := by
  have hp := trio_energy_pos P p
  rw [trioSingular,trioGap,trioKernel,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

theorem trio_singular_bound (P : LabPoint) (hm : Measurable u)
    (hi : Integrable (fun x => ‖u x‖^2)) :
    Integrable (fun p => ‖trioSingular P u p‖^2) ∧
    massNorm (trioSingular P u) ≤ 4*π^2/√P.μ * massNorm u := by
  obtain ⟨hf,_,hg⟩ := trio_gap_identity P.pos P.small P.shift.le P.shift hm hi
  simp only [massNorm,trio_singular_sq]
  have ht := P.shift
  refine ⟨hf,hg.trans ((mul_le_mul_of_nonneg_left
    (trio_row_bounds P.pos P.small P.μ P.shift hm hi).2 (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)⟩
  unfold massNorm
  rw [← two_mul]
  field_simp

lemma trio_singular_admissible (P : LabPoint) (hu : TrioInitial u) :
    TrioAdmissible P (trioSingular P u) u :=
  ⟨hu,trio_singular_measurable P hu.1,(trio_singular_bound P hu.1 (trio_initial_iff.mp hu).2).1,
    by unfold trioDensity trioRegular; simp⟩

lemma trio_singular_form (P : LabPoint) (u : Vector3) (ν : ℝ) :
    trioForm P ν (trioSingular P u) u = -P.μ*massNorm (trioSingular P u) +
      4*π^2*(trioT P.a P.μ u + ν*massNorm u) := by
  simp [trioForm,trioDensity,trioRegular]

lemma trio_shift_density (ha : R.a = P.a) (ψ : TrioWave) (u : Vector3) (p : Pair3) :
    trioDensity R ψ u p = trioDensity P ψ u p + (R.μ-P.μ)*‖ψ p‖^2 -
      (R.μ-P.μ)*trioGap P.a P.μ R.μ u p := by
  have hv : trioEnergy R.a R.μ p = trioEnergy P.a P.μ p + (R.μ-P.μ) := by
    rw [ha,trioEnergy,trioEnergy]; ring
  have hp := trio_energy_pos P p
  have hq := trio_energy_pos R p
  have he : 1/trioEnergy P.a P.μ p - 1/trioEnergy R.a R.μ p =
      (R.μ-P.μ)*trioKernel P.a P.μ R.μ p := by
    rw [trioKernel,← ha,ha]
    have hr : trioEnergy P.a R.μ p = trioEnergy R.a R.μ p := by rw [ha]
    rw [hr]
    field_simp
    linarith only [hv]
  simp only [trioDensity,trioRegular,Pi.sub_apply,trioSingular,
    regular_expansion (trio_energy_pos _ _),trioGap,← mul_assoc (R.μ-P.μ) (trioKernel _ _ _ _),← he]
  linarith only [congrArg (· * ‖ψ p‖^2) hv]

theorem trio_full_shift (ha : R.a = P.a) (h : TrioAdmissible P ψ u) (ν : ℝ) :
    TrioAdmissible R ψ u ∧ trioForm R ν ψ u = trioForm P ν ψ u := by
  have hi := (trio_gap_identity P.pos P.small P.shift.le R.shift h.charge.1
    (trio_initial_iff.mp h.charge).2).1
  have hv := trio_charge_increment P.pos P.small P.shift.le R.shift h.charge
  have hd := funext (trio_shift_density ha ψ u)
  have hj := h.finite.const_mul (R.μ-P.μ)
  have hk : Integrable (fun x => trioDensity P ψ u x + (R.μ-P.μ)*‖ψ x‖^2) :=
    h.regular.add hj
  refine ⟨⟨h.charge,h.measurable,h.finite,by rw [hd]; exact hk.sub (hi.const_mul _)⟩,?_⟩
  rw [trioForm,trioForm,hd,integral_sub hk (hi.const_mul _),integral_add h.regular hj,
    integral_const_mul,integral_const_mul,hv,ha]
  unfold massNorm
  ring

theorem trio_full_lower {α : ℝ} (h : CriticalRatio α) (hr : P.a/(1-P.a) ≤ α)
    (hu : TrioAdmissible P ψ u) (ν : ℝ) :
    -64 * (max 0 (-ν))^2 * massNorm ψ ≤ trioForm P ν ψ u := by
  have hb (m : ℝ) (hm : 0 < m) (hν : 0 ≤ √m/8+ν) :
      -m*massNorm ψ ≤ trioForm P ν ψ u := by
    let R := withShift P m hm
    obtain ⟨_,hf⟩ := trio_full_shift (P:=P) (R:=R) rfl hu ν
    rw [← hf,trioForm]
    have h₁ : 0 ≤ ∫ p, trioDensity R ψ u p :=
      integral_nonneg fun p => mul_nonneg (trio_energy_pos R p).le (sq_nonneg _)
    have h₂ : 0 ≤ trioT R.a R.μ u + ν*massNorm u := by
      have hh := trio_charge_lower h P.pos P.small hr hm hu.charge
      change 0 ≤ trioT P.a m u + ν*massNorm u
      linarith only [hh,mul_nonneg hν (mass_norm_nonneg u)]
    change -R.μ*massNorm ψ ≤ _
    linarith only [h₁,mul_nonneg (by positivity : 0 ≤ 4*π^2) h₂]
  rcases lt_or_ge ν 0 with hn|hn
  · rw [max_eq_right (by linarith : 0 ≤ -ν),show -64*(-ν)^2 = -(8*(-ν))^2 by ring]
    have hz : 0 < -ν := neg_pos.mpr hn
    apply hb _ (by positivity)
    rw [Real.sqrt_sq (by positivity)]
    linarith
  rw [max_eq_left (by linarith : -ν ≤ 0)]
  norm_num
  by_contra! hf
  have hp := mass_norm_nonneg ψ
  let m := -trioForm P ν ψ u / (massNorm ψ+1)
  have hm : 0 < m := div_pos (neg_pos.mpr hf) (by positivity)
  have hk : m*(massNorm ψ+1) = -trioForm P ν ψ u := div_mul_cancel₀ _ (by positivity)
  linarith [hb m hm (by positivity)]

end
end Stability

