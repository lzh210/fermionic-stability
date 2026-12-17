import Stability.GridTotal
import Stability.GridAdd

/-! Certified integral bounds up to the last 2^-40 of the radial
variable, including the full angular interval. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

def gridCut := gridReal gridEnd

lemma grid_cut_eq : gridCut = 1-1/1099511627776 := by
  norm_num [gridCut,gridReal,gridEnd,gridScale]

lemma grid_cut_range : 0 < gridCut ∧ gridCut < 1 := by rw [grid_cut_eq]; norm_num

lemma grid_cell_full : GridInside firstBox := by unfold GridInside firstBox; decide

lemma open_half_flip (f : ℝ → ℝ≥0∞) (hf : ∀ u, f (-u) = f u) :
    (∫⁻ u in Ioo (-1:ℝ) 0, f u) = ∫⁻ u in Ioo (0:ℝ) 1, f u := by
  have hm : (fun u : ℝ => -u) '' Ioo 0 1 = Ioo (-1) 0 := by
    ext u
    constructor
    · rintro ⟨t,⟨hl,hr⟩,rfl⟩; constructor <;> linarith
    rintro ⟨hl,hr⟩; exact ⟨-u,⟨by linarith,by linarith⟩,neg_neg u⟩
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun u => -u) (-1) (Ioo 0 1) x :=
    fun x _ => (hasDerivAt_id' x).neg.hasDerivWithinAt
  have hi : InjOn (fun u : ℝ => -u) (Ioo 0 1) := fun _ _ _ _ h => neg_injective h
  rw [← hm,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hi]
  simp only [hf,abs_neg,abs_one,ENNReal.ofReal_one,one_mul]

lemma grid_strip_double (α : ℝ) (h : Bool) (a b : ℝ) :
    rectArea (gridDensity α h) a b (-1) 1 =
    rectArea (gridDensity α h) a b 0 1 + rectArea (gridDensity α h) a b 0 1 := by
  have hm : Measurable (gridDensity α h) := rectangle_meas _ _
  rw [rect_area_add_u (by norm_num : (-1:ℝ) ≤ 0) zero_le_one hm]
  congr 1
  exact lintegral_congr fun s =>
    open_half_flip (fun t => ENNReal.ofReal (gridDensity α h (s,t)))
      (fun u => congrArg ENNReal.ofReal (rectangle_even _ _ s u))

theorem grid_verified {α : ℝ} (ha : CriticalRatio α) {h : Bool} {k : ℤ}
    (g : GridOK h firstBox k) :
    rectArea (gridDensity α h) 0 gridCut (-1) 1 ≤ ENNReal.ofReal (2*scoreReal k) := by
  have hl := score_nonneg (grid_ok_ordered g).2.2
  have hh := grid_area_bound ha g grid_cell_full
  have hz : gridReal 0 = 0 := by simp [gridReal]
  have ho : gridReal gridScale = 1 := div_self grid_scale_real.ne'
  simp only [gridArea,firstBox,hz,ho] at hh
  rw [grid_strip_double,two_mul,ENNReal.ofReal_add hl hl]
  exact add_le_add hh hh

theorem heavy_bulk {α : ℝ} (ha : CriticalRatio α) :
    rectArea (gridDensity α true) 0 gridCut (-1) 1 ≤
    ENNReal.ofReal (590054985001/1000000000000) := by
  apply (grid_verified ha heavy_grid_ok).trans (ENNReal.ofReal_le_ofReal _)
  norm_num [scoreReal,heavyGridScore,jetScale,gridScale]

theorem light_bulk {α : ℝ} (ha : CriticalRatio α) :
    rectArea (gridDensity α false) 0 gridCut (-1) 1 ≤
    ENNReal.ofReal (31764333650/1000000000000) := by
  apply (grid_verified ha light_grid_ok).trans (ENNReal.ofReal_le_ofReal _)
  norm_num [scoreReal,lightGridScore,jetScale,gridScale]

end
end Stability
