import Stability.SlopeTransfer

/-! Discharge both remaining real inequalities. The last strip is
bounded using the difference estimate relative to its limiting face. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 710000

variable {α : ℝ}

lemma endpoint_integral (b : Bool) (h : CriticalRatio α) :
    rectArea (gridDensity α b) gridCut 1 (-1) 1 ≤
      ENNReal.ofReal (2*(slopeCap b:ℝ)/1099511627776) := by
  calc
    _ ≤ ∫⁻ _s in Ioo gridCut 1, ∫⁻ _u in Ioo (-1:ℝ) 1, ENNReal.ofReal (slopeCap b:ℝ) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      apply setLIntegral_mono' measurableSet_Ioo
      intro u hu
      exact ENNReal.ofReal_le_ofReal (endpoint_pointwise b h hs (in_standard hu))
    _ = _ := by
      rw [setLIntegral_const,setLIntegral_const,Real.volume_Ioo,Real.volume_Ioo,
        grid_cut_eq,← ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 1- -1),
        ← ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 1-(1-1/1099511627776))]
      congr 1
      ring

theorem strip_upper {b : Bool} (h : CriticalRatio α) {U : ℝ} (hU : 0 ≤ U)
    (he : rectArea (gridDensity α b) 0 gridCut (-1) 1 ≤ ENNReal.ofReal U) :
    stripIntegral (gridDensity α b) ≤
    ENNReal.ofReal (U+2*(slopeCap b:ℝ)/1099511627776) := by
  have hp : (0:ℝ) ≤ (slopeCap b:ℝ) := by cases b <;> norm_num [slopeCap]
  change rectArea _ 0 1 (-1) 1 ≤ _
  rw [rect_area_add_s grid_cut_range.1.le grid_cut_range.2.le,ENNReal.ofReal_add hU (by positivity)]
  exact add_le_add he (endpoint_integral b h)

theorem heavy_rectangle (h : CriticalRatio α) :
    stripIntegral (rectangleDensity (1-1/(1+α)) heavyPlan) ≤ ENNReal.ofReal (594/1000) := by
  refine (strip_upper h (by norm_num : (0:ℝ) ≤ 590054985001/1000000000000) (heavy_bulk h)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  norm_num [slopeCap]

theorem light_rectangle (h : CriticalRatio α) :
    stripIntegral (rectangleDensity (1/(1+α)) lightPlan) ≤ ENNReal.ofReal (33/1000) := by
  refine (strip_upper h (by norm_num : (0:ℝ) ≤ 31764333650/1000000000000) (light_bulk h)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  norm_num [slopeCap]

end
end Stability
