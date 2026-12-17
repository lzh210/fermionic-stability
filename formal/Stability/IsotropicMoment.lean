import Stability.ShiftIntegrals
import Stability.TrimerAnnulus

/-! Directional second moments under a radial measure. Averaging over
three orthonormal directions avoids any angular coordinate convention. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 560000

def projectedMoment (f : ℝ → ℝ) (n z : Momentum) := f ‖z‖*⟪n,z⟫^2

lemma projected_moment_integrable {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun z : Momentum => f ‖z‖*‖z‖^2))
    {n : Momentum} (hn : ‖n‖ = 1) : Integrable (projectedMoment f n) := by
  apply hi.norm.mono'
  · apply Measurable.aestronglyMeasurable
    unfold projectedMoment
    fun_prop
  filter_upwards with z
  have h := abs_real_inner_le_norm n z
  rw [hn,one_mul] at h
  rw [projectedMoment,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg ⟪n,z⟫),abs_of_nonneg (sq_nonneg ‖z‖),← sq_abs ⟪n,z⟫]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (abs_nonneg _)

lemma projected_moment_sum (f : ℝ → ℝ) (z : Momentum) :
    (∑ i : Fin 3, projectedMoment f (EuclideanSpace.single i 1) z) = f ‖z‖*‖z‖^2 := by
  simp [projectedMoment,EuclideanSpace.inner_single_left,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,Finset.mul_sum]

lemma projected_moment_average {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun z : Momentum => f ‖z‖*‖z‖^2))
    {n : Momentum} (hn : ‖n‖ = 1) :
    (∫ z, projectedMoment f n z) = (∫ z : Momentum, f ‖z‖*‖z‖^2)/3 := by
  let v := fun i : Fin 3 => (EuclideanSpace.single i 1 : Momentum)
  have hu (i : Fin 3) : ‖v i‖ = 1 := by simp [v]
  have hd (i : Fin 3) : (∫ z, projectedMoment f (v i) z) = ∫ z, projectedMoment f n z := by
    let R := Submodule.reflection (Submodule.span ℝ ({n-v i} : Set Momentum))ᗮ
    have he : R n = v i := Submodule.reflection_sub (hn.trans (hu i).symm)
    rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (projectedMoment f (v i))]
    simp only [projectedMoment,← he,R.norm_map,R.inner_map_map]
  simp_rw [← projected_moment_sum f]
  rw [integral_finset_sum _ (fun i _ => projected_moment_integrable hf hi (hu i))]
  simp_rw [hd]
  simp

def lowerRad (s : ℝ) := qRad s/(s^3*(1+s^2)^2)
def upperRad (s : ℝ) := 1/(s^3*(1+s)^4)

lemma lower_momentum :
    (∫ z : Momentum, lowerRad ‖z‖*‖z‖^2) = 4*π*((π-3)/2) := by
  rw [momentum_radial (fun s => lowerRad s*s^2),← q_rad_main]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have h : 0 < s := hs
  unfold lowerRad
  field_simp

lemma upper_momentum :
    (∫ z : Momentum, upperRad ‖z‖*‖z‖^2) = 4*π*(1/6) := by
  rw [momentum_radial (fun s => upperRad s*s^2),← q_rad_upper]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have h : 0 < s := hs
  unfold upperRad
  field_simp

theorem lower_projected {n : Momentum} (hn : ‖n‖ = 1) :
    Integrable (projectedMoment lowerRad n) ∧
    (∫ z, projectedMoment lowerRad n z) = 4*π*((π-3)/2)/3 := by
  have hi := positive_integral_integrable (lower_momentum.symm ▸
    (show 0 < 4*π*((π-3)/2) by have : 0 < π-3 := sub_pos.mpr Real.pi_gt_three; positivity)
    : 0 < ∫ z : Momentum, lowerRad ‖z‖*‖z‖^2)
  have hf : Measurable lowerRad := by unfold lowerRad qRad; fun_prop
  exact ⟨projected_moment_integrable hf hi hn,by rw [projected_moment_average hf hi hn,lower_momentum]⟩

theorem upper_projected {n : Momentum} (hn : ‖n‖ = 1) :
    Integrable (projectedMoment upperRad n) ∧
    (∫ z, projectedMoment upperRad n z) = 4*π*(1/6)/3 := by
  have hi := positive_integral_integrable
    (show 0 < ∫ z : Momentum, upperRad ‖z‖*‖z‖^2 by rw [upper_momentum]; positivity)
  have hf : Measurable upperRad := by unfold upperRad; fun_prop
  exact ⟨projected_moment_integrable hf hi hn,by rw [projected_moment_average hf hi hn,upper_momentum]⟩

end
end Stability
