import Stability.InternalGeometry

/-! The two nonnegative defects. A small fraction of the adverse
heavy-channel defect pays for the light exchange. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 760000

def singleDefect (b : ℝ) (u : Charge) := cost6 (homD b) u-adverseSingle b u
def pairDefect (b : ℝ) (u : Charge) := cost6 (homD b) u-adversePair b u

lemma pair_slice_bound {ω : ℝ} (hω : 0 ≤ ω) {u v : Momentum → ℂ}
    (hu : PairSlice ω u) (hv : PairSlice ω v) :
    formValue volume (pairKernel ω) (halfSum u v) ≤
      ((∫ x, pairDensity ω u x)+(∫ x, pairDensity ω v x))/2 := by
  have he := (pair_half_slices hu hv).1
  have hh := (pair_mixed_bound hω he.meas he.meas he.finite he.finite).2
  rw [pair_regular_value he]
  have hl := le_trans (le_abs_self _) (norm_integral_le_integral_norm (μ:=volume)
    (mixedPair (pairKernel ω) (halfSum u v) (halfSum u v)))
  have hj := hl.trans hh
  rw [show ∀ a : ℝ, (a+a)/2 = a by intro a; ring] at hj
  refine hj.trans ?_
  rw [← integral_add hu.finite hv.finite,← integral_div]
  apply integral_mono he.finite ((hu.finite.add hv.finite).div_const 2)
  intro x
  have hn : 0 ≤ pairDiagonal ω x := Real.sqrt_nonneg _
  simp only [pairDensity,Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (half_sum_square u v x)) hn]

variable {b s : ℝ} {u : Pair3 → ℂ}

theorem pair_defect_nonneg (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    0 ≤ pairDefect b u := by
  have hi := pair_density_integrable hb ha hu
  have hm := pair_charge_measurable b hu.meas
  have hp := (pair_line_signed (center_omega_measurable _ _) (center_omega_even _ _)
    zero_lt_one hm hi).1
  obtain ⟨hj,hv⟩ := paired_average_integral hi
  have hq : (∫ p, pairD (centerOmega b 0) (pairCharge b u) p) = cost6 (homD b) u := by
    rw [cost6,← (preserving_pair_change b).integral_comp' (fun p => homD b p * ‖u p‖^2)]
    apply integral_congr_ae
    filter_upwards with p
    rcases p with ⟨S,q⟩
    rw [pair_change_D hb ha]
    rfl
  rw [pairDefect,sub_nonneg,← hq,← hv]
  apply integral_mono_ae hp hj
  filter_upwards [pair_good (center_omega_even _ _) hm hi] with S hS
  simp only [pairedAverage,pairD,center_omega_even]
  exact pair_slice_bound (Real.sqrt_nonneg _) hS.1 hS.2

lemma heavy_energy_integrable (hb : 0 < b) (ha : b < 1) (hu : BaseCharge b u) :
    Integrable (fun q => heavyEnergy b q*‖u q‖^2) := by
  apply dominated_density hu ((spectator_measurable _).comp measurable_swap)
  filter_upwards with q
  change |heavyEnergy b q| ≤ _
  rw [abs_of_nonneg (heavy_energy_nonneg _ _)]
  exact heavy_energy_le hb ha q

lemma spectator_cost_bound (hb : b ∈ Ioc (0:ℝ) (137/2000)) (hu : BaseCharge b u) :
    (∫ q, spectatorDensity b u q) ≤ 2*(cost6 (homD b) u - cost6 (heavyEnergy b) u) := by
  have ha := (light_parameters hb).1
  have hm := hu.meas
  have hi : Integrable (spectatorDensity b u) := by
    apply (hu.finite.const_mul 2).mono'
    · apply Measurable.aestronglyMeasurable
      unfold spectatorDensity momentumDiagonal; fun_prop
    filter_upwards with q
    have hh : 0 ≤ heavyD b := by linarith [(light_parameters hb).2.2.1]
    change ‖heavyD b*‖q.2‖^2 / homD b q * ‖u q‖^2‖ ≤ 2*(homD b q*‖u q‖^2)
    have hD := homD_nonneg b q
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ heavyD b*‖q.2‖^2 / homD b q * ‖u q‖^2),
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [spectator_comparison hb.1 ha q,heavy_energy_nonneg b q]
  have hj := heavy_energy_integrable hb.1 ha hu
  change _ ≤ 2*((∫ q, diagonalDensity b u q)-_)
  rw [cost6,← integral_sub hu.finite hj,← integral_const_mul]
  apply integral_mono hi ((hu.finite.sub hj).const_mul _)
  intro q
  change heavyD b*‖q.2‖^2 / homD b q * ‖u q‖^2 ≤ 2*(homD b q*‖u q‖^2-heavyEnergy b q*‖u q‖^2)
  linarith only [mul_le_mul_of_nonneg_right (spectator_comparison hb.1 ha q) (sq_nonneg ‖u q‖)]

theorem light_absorption {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hc : angularNorm (1-lightMass r) = 1) (hu : BaseCharge (lightMass r) u) :
    8/9*(cost6 (homD (lightMass r)) u-oddInternal (1-lightMass r) (u ∘ Prod.swap)) ≤
    singleDefect (lightMass r) u := by
  have hb := critical_light hr he
  have ha := (light_parameters hb).1
  have h₀ : cost6 (heavyEnergy (lightMass r)) u ≤ cost6 (homD (lightMass r)) u :=
    integral_mono (heavy_energy_integrable hb.1 ha hu) hu.finite fun q =>
      mul_le_mul_of_nonneg_right (heavy_energy_le hb.1 ha q) (sq_nonneg _)
  unfold singleDefect adverseSingle
  linarith only [light_internal_bound hr he hu,spectator_cost_bound hb hu,
    heavy_bare_bound hb.1 ha hc hu,h₀]

end
end Stability
