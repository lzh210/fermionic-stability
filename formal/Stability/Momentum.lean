import Stability.LightIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Three-dimensional momentum space with the Euclidean norm and canonical
Lebesgue measure. Change the chosen projection axis by an isometry. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section

abbrev Momentum := EuclideanSpace ℝ (Fin 3)
def axis : Momentum := EuclideanSpace.single 0 1
def cartesian : Momentum ≃ᵐ Space3 :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ))))

lemma cartesian_apply (x : Momentum) : cartesian x = (x 0,x 1,x 2) := rfl

lemma cartesian_volume : MeasurePreserving cartesian := by
  have h₁ := EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h₃ := (MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    (volume_preserving_piFinTwo (fun _ => ℝ))
  exact (h₃.comp h₂).comp h₁

lemma cartesian_square (x : Momentum) : square3 (cartesian x) = ‖x‖^2 := by
  rw [cartesian_apply,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ,square3,square2,Real.norm_eq_abs]

lemma cartesian_sub (x y : Momentum) : cartesian (x-y) = cartesian x-cartesian y := rfl

def lightProjection (n h z : Momentum) :=
  |⟪n,z⟫|/((1+‖z‖^2)^2 * ‖z-h‖^2)

lemma projection_rotation {n : Momentum} (hn : ‖n‖ = 1) :
    ∃ R : Momentum ≃ₗᵢ[ℝ] Momentum, ∀ z : Momentum, (cartesian (R z)).1 = ⟪n,z⟫ := by
  have he : ‖n‖ = ‖axis‖ := by simp [axis,hn]
  let R := Submodule.reflection (Submodule.span ℝ ({n-axis} : Set Momentum))ᗮ
  have hr : R n = axis := Submodule.reflection_sub he
  refine ⟨R,fun z => ?_⟩
  rw [← R.inner_map_map n z, hr,axis,EuclideanSpace.inner_single_left,cartesian_apply]
  simp

theorem projection_integral {n h : Momentum} (hn : ‖n‖ = 1) {l : ℝ}
    (hl : 0 ≤ l) (hh : 30*‖h‖^2 ≤ 1-l^2) :
    Integrable (lightProjection n h) ∧
    l * (∫ z, lightProjection n h z) ≤ π*(126/125) := by
  obtain ⟨R,hr⟩ := projection_rotation hn
  let T := cartesian ∘ R
  let k := T h
  have hv : MeasurePreserving T := cartesian_volume.comp R.measurePreserving
  have hm : MeasurableEmbedding T := cartesian.measurableEmbedding.comp
    R.toHomeomorph.measurableEmbedding
  have he : lightProjection n h = contactLight k ∘ T := by
    ext z
    dsimp only [lightProjection,contactLight,k,T,Function.comp]
    rw [hr,← cartesian_sub,← map_sub,cartesian_square,cartesian_square,
      R.norm_map,R.norm_map]
  have hk : 30*square3 k ≤ 1-l^2 := by
    unfold k T
    rw [Function.comp_apply,cartesian_square,R.norm_map]
    exact hh
  rw [he]
  refine ⟨(hv.integrable_comp (light_convolution_integral k).1.aestronglyMeasurable).mpr (light_convolution_integral k).1,?_⟩
  rw [show (∫ z, (contactLight k ∘ T) z) = ∫ z, contactLight k z from
    hv.integral_comp hm _]
  exact light_convolution_bound hl hk

end
end Stability

