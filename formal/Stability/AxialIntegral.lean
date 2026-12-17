import Stability.AxialRadius

/-! An axial integration formula on Euclidean three-space.
The polar cosine is uniform, also when the integral is infinite. -/
open Real Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 540000

lemma cos_interval_image {r : ℝ} (hr : 0 < r) :
    (fun u => r*u) '' Ioo (-1:ℝ) 1 = Ioo (-r) r := by
  ext t
  constructor
  · rintro ⟨u,⟨ha,hb⟩,rfl⟩
    constructor <;> nlinarith
  rintro ⟨ha,hb⟩
  refine ⟨t/r,⟨(lt_div_iff₀ hr).mpr ?_,(div_lt_iff₀ hr).mpr ?_⟩,mul_div_cancel₀ _ hr.ne'⟩ <;>
    linarith

lemma axial_line (f : Plane → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioo (-r) r, ENNReal.ofReal (2*π*r)*f (r,t/r)) =
    ∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (2*π*r^2)*f (r,u) := by
  have hd : ∀ u ∈ Ioo (-1:ℝ) 1, HasDerivWithinAt (fun v => r*v) r (Ioo (-1) 1) u := by
    intro u _
    simpa using ((hasDerivAt_id' u).const_mul r).hasDerivWithinAt (s:=Ioo (-1) 1)
  have hi : InjOn (fun v => r*v) (Ioo (-1:ℝ) 1) :=
    fun _ _ _ _ h => mul_left_cancel₀ hr.ne' h
  rw [← cos_interval_image hr,lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo hd hi]
  simp_rw [mul_div_cancel_left₀ _ hr.ne',abs_of_pos hr,← mul_assoc,
    ← ENNReal.ofReal_mul hr.le,show r*(2*π*r)=2*π*r^2 by ring]

def axialCone (f : Plane → ℝ≥0∞) (t r : ℝ) :=
  if |t| < r then ENNReal.ofReal (2*π*r)*f (r,t/r) else 0

lemma axial_plane {f : Plane → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    (∫⁻ z : Plane, f (√(square3 (t,z)),t/√(square3 (t,z)))) =
      ∫⁻ r in Ioi (0:ℝ), axialCone f t r := by
  simp only [square3]
  rw [axial_transverse t (g:=fun r => f (r,t/r)) (by fun_prop)]
  have he : axialCone f t = (Ioi |t|).indicator
      (fun r => ENNReal.ofReal (2*π*r)*f (r,t/r)) := by
    funext r; simp [axialCone,indicator]
  rw [he,setLIntegral_indicator measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (abs_nonneg t))]

lemma axial_cartesian {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : Space3, f (√(square3 x),x.1/√(square3 x))) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (2*π*r^2)*f (r,u) := by
  have hm : Measurable (Function.uncurry (axialCone f)) := by
    unfold Function.uncurry axialCone
    apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hg : Measurable square3 := by unfold square3 square2; fun_prop
  rw [Measure.volume_eq_prod,lintegral_prod _ (by fun_prop)]
  simp_rw [axial_plane hf]
  rw [lintegral_lintegral_swap (f:=axialCone f) hm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [← axial_line f hr,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  simp [axialCone,indicator,abs_lt]

theorem axial_lintegral {n : Momentum} (hn : ‖n‖ = 1)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k : Momentum, f (‖k‖,⟪n,k⟫/‖k‖)) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (2*π*r^2)*f (r,u) := by
  obtain ⟨R,hr⟩ := projection_rotation hn
  have hv : MeasurePreserving (cartesian ∘ R) := cartesian_volume.comp R.measurePreserving
  have hg : Measurable square3 := by unfold square3 square2; fun_prop
  rw [← axial_cartesian hf,← hv.lintegral_comp (f:=fun x => f
    (√(square3 x),x.1/√(square3 x))) (by fun_prop)]
  simp only [Function.comp_apply,hr,cartesian_square,R.norm_map,Real.sqrt_sq (norm_nonneg _)]

end
end Stability
