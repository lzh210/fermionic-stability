import Stability.ShiftedSingle
import Stability.InternalPair

/-! The two critical diagonal ratios cannot both be close to one.
The elementary estimate q = b S - k suffices for the required gap. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 710000

variable {b : ℝ}

lemma heavy_energy_nonneg (b : ℝ) (p : Pair3) : 0 ≤ heavyEnergy b p := by
  unfold heavyEnergy spectatorEnergy bareD
  positivity

lemma heavy_energy_le (hb : 0 < b) (ha : b < 1) (p : Pair3) : heavyEnergy b p ≤ homD b p :=
  (shifted_bare (sub_pos.mpr ha) (sub_lt_self 1 hb) p.swap).trans_eq (homD_flip b p)

lemma heavy_energy_sq (hb : 0 < b) (ha : b < 1) (p : Pair3) :
    homD b p ^2 = heavyEnergy b p ^2 + heavyD b * ‖p.2‖^2 := by
  have h := shifted_light_squares (sub_pos.mpr ha) (sub_lt_self 1 hb) p.swap
  rw [homD_flip,lightOffset,show 1+(1-b)=2-b by ring] at h
  rw [heavyEnergy,heavyD]
  rw [h]
  dsimp only [Prod.swap]
  ring

lemma relative_energy_sq (hb : 0 < b) (ha : b < 1) (p : Pair3) :
    homD b p ^2 = relativeEnergy b p ^2 + 2*b*(1-b)*‖p.1+p.2‖^2 := by
  let q := (pairChange b).symm p
  have h : q.1 = p.1+p.2 := rfl
  have he := pair_change_D hb ha q.1 q.2
  rw [Prod.mk.eta,show pairChange b q = p from (pairChange b).apply_symm_apply p] at he
  rw [he,pair_diagonal_sq,center_omega_sq hb ha le_rfl,h]
  change ‖q.2‖^2+_ = ‖q.2‖^2+_
  ring

lemma relative_energy_le (hb : 0 < b) (ha : b < 1) (p : Pair3) : relativeEnergy b p ≤ homD b p := by
  have h := sub_pos.mpr ha
  apply le_of_sq_le_sq _ (homD_nonneg b p)
  rw [relative_energy_sq hb ha]
  exact le_add_of_nonneg_right (by positivity)

lemma relative_energy_triangle (hb : 0 < b) (p : Pair3) :
    relativeEnergy b p ^2 ≤ 6*b^2*‖p.1+p.2‖^2+6/5*‖p.2‖^2 := by
  have he : relativeEnergy b p = ‖b • (p.1+p.2)-p.2‖ := by
    change ‖b • p.1-(1-b) • p.2‖ = _
    congr 1
    module
  have hv := norm_sub_le (b • (p.1+p.2)) p.2
  rw [norm_smul,Real.norm_of_nonneg hb.le] at hv
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
  nlinarith [sq_nonneg (5*b*‖p.1+p.2‖-‖p.2‖)]

theorem internal_angle (hb : b ∈ Ioc (0:ℝ) (137/2000)) (p : Pair3) :
    heavyEnergy b p + relativeEnergy b p ≤ 8/5 * homD b p := by
  obtain ⟨ha,_,hh,_⟩ := light_parameters hb
  have h₁ : 24/5*b^2 ≤ 2/5*b*(1-b) := by
    nlinarith [hb.1,hb.2,mul_nonneg hb.1.le (sub_nonneg.mpr hb.2)]
  have h₂ : 4/5*relativeEnergy b p^2 ≤ heavyD b*‖p.2‖^2 + 2/5*b*(1-b)*‖p.1+p.2‖^2 := by
    linarith only [relative_energy_triangle hb.1 p,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖p.1+p.2‖),
      mul_le_mul_of_nonneg_right hh (sq_nonneg ‖p.2‖),sq_nonneg ‖p.2‖]
  have h₃ : heavyEnergy b p^2+relativeEnergy b p^2 ≤ 6/5*homD b p^2 := by
    linarith only [h₂,heavy_energy_sq hb.1 ha p,relative_energy_sq hb.1 ha p]
  have h₄ := homD_nonneg b p
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h₃,sq_nonneg (heavyEnergy b p-relativeEnergy b p),sq_nonneg (homD b p)]

theorem internal_separation (hb : b ∈ Ioc (0:ℝ) (137/2000)) {p : Pair3} (hp : 0 < homD b p) :
    2/5 ≤ (1-heavyEnergy b p/homD b p)+(1-relativeEnergy b p/homD b p) := by
  field_simp
  linarith only [internal_angle hb p]

lemma spectator_comparison (hb : 0 < b) (ha : b < 1) (p : Pair3) :
    heavyD b*‖p.2‖^2 / homD b p ≤ 2*(homD b p-heavyEnergy b p) := by
  rcases (homD_nonneg b p).eq_or_lt with h|h
  · rw [← h,div_zero]
    linarith [heavy_energy_le hb ha p]
  rw [div_le_iff₀ h]
  linarith only [heavy_energy_sq hb ha p,sq_nonneg (homD b p-heavyEnergy b p)]

end
end Stability
