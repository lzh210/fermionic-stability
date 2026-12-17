import Stability.Rectangle

/-! The compact scalar version of the threshold theorem.
All inputs are explicit elementary functions on the same rectangle. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 1300000

def heavyPlan : StripPlan := ⟨47/200,1,7/10,7/5,113/100,8/25,17/20⟩
def lightPlan : StripPlan := ⟨31/1000,0,2,5,1,2,11/20⟩

lemma heavy_plan_pos : PlanPos heavyPlan := by constructor <;> norm_num [heavyPlan]
lemma light_plan_pos : PlanPos lightPlan := by constructor <;> norm_num [lightPlan]

@[fun_prop] lemma atan_f_meas : Measurable atanF := by
  unfold atanF
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  exact (continuous_arctan.measurable.comp continuous_sqrt.measurable).div continuous_sqrt.measurable

lemma rectangle_meas (c : ℝ) (P : StripPlan) : Measurable (rectangleDensity c P) := by
  unfold rectangleDensity
  simp only [rectNumerator,directGram,crossGram,diagonalTerm,oppositeTerm,
    scalarPair,scalarLinear,scalarInverse,stripPrice,tangentPrice,linearPrice,gramCoef,rectWeight,
    tangentSize,stripM,stripA,stripE,stripX,stripD,stripZ,stripB]
  fun_prop

lemma rectangle_kernel {c C : ℝ} {P : StripPlan} (hc : 0 < c) (hc' : c < 1)
    (hp : PlanPos P) (hC : 0 ≤ C) (hb : stripIntegral (rectangleDensity c P) ≤ ENNReal.ofReal C) :
    KernelEstimate c P.d P.e (P.ρ * jacRatio c) C := by
  apply kernel_of_strip hc hc' hp hC _ (rectangle_meas c P) hb
  intro s u h z hs g
  exact (vector_density_eq P hc hc' hs.2 g).le

theorem rectangle_threshold {α : ℝ} (h : CriticalRatio α)
    (hH : stripIntegral (rectangleDensity (1-1/(1+α)) heavyPlan) ≤ ENNReal.ofReal (594/1000))
    (hL : stripIntegral (rectangleDensity (1/(1+α)) lightPlan) ≤ ENNReal.ofReal (33/1000))
    (P : LabPoint) (ν : ℝ) :
    (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
    (P.a/(1-P.a) ∈ Icc (1/α) α → BoundAt P ν (-2500*(max 0 (-ν))^2)) := by
  have ha := h.1
  have hb : 0 < 1/(1+α) := by positivity
  have hc : 1/(1+α) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hd := sub_pos.mpr hc
  have he := sub_lt_self 1 hb
  exact kernel_threshold h
    (mul_pos heavy_plan_pos.scale (jac_ratio_pos hd he))
    (mul_pos light_plan_pos.scale (jac_ratio_pos hb hc))
    (rectangle_kernel hd he heavy_plan_pos (by norm_num) hH)
    (rectangle_kernel hb hc light_plan_pos (by norm_num) hL) P ν

end
end Stability
