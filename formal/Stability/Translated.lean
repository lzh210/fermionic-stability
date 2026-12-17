import Stability.Spectator

/-! Exact translation of the two single-exchange kernels. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 670000

def lineTranslation (a : ℝ) (k : Momentum) (q : Pair3) :=
  (q.1+lightShift a k,q.2+lightShift a k)

lemma preserving_line_translation (a : ℝ) (k : Momentum) :
    MeasurePreserving (lineTranslation a k) volume volume :=
  (measurePreserving_add_right volume (lightShift a k)).prod
    (measurePreserving_add_right volume (lightShift a k))

lemma embedding_line_translation (a : ℝ) (k : Momentum) :
    MeasurableEmbedding (lineTranslation a k) :=
  (Homeomorph.addRight (lightShift a k)).measurableEmbedding.prodMap
    (Homeomorph.addRight (lightShift a k)).measurableEmbedding

variable {a σ : ℝ}

lemma translated_square (ha : 0 < a) (k p t : Momentum) :
    singleSquare a (p+lightShift a k,-(t+lightShift a k))+lightOffset a k =
      kinetic a k p t := by
  simp only [kinetic_identity ha,singleSquare,norm_neg,inner_neg_right]
  ring

lemma translated_physical (ha : 0 < a) (k p t : Momentum) (σ : ℝ) :
    physicalSingle a (lightOffset a k+σ) (p+lightShift a k,t+lightShift a k) =
      1/(2*π^2*(kinetic a k p t+σ)) := by
  simp only [physicalSingle,singleKernel,← add_assoc,translated_square ha]

lemma translated_odd (ha : 0 < a) (k p t : Momentum) :
    oddSingle a (lightOffset a k) (p+lightShift a k,t+lightShift a k) =
      oddExchange a k (p,t) := by
  have h := translated_square ha k p (reflected a k t)
  rw [reflected,sub_add_cancel,neg_neg] at h
  simp only [oddSingle,reflectedKernel,singleKernel,inversion_apply,translated_square ha,h,
    oddExchange,exchangeKernel,reflected]

lemma translated_density (ha : 0 < a) (u : Charge) (k : Momentum) (q : Pair3) (σ : ℝ) :
    singleJoint a σ u (k,q) =
    (kernelForm (physicalSingle a (lightOffset a k+σ)) (spectatorLine a u k)
      (lineTranslation a k q)).re := by
  simp only [singleJoint,kernelForm,lineTranslation,translated_physical ha,
    spectatorLine,add_sub_cancel_right,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma translated_odd_density (ha : 0 < a) (u : Charge) (k : Momentum) (q : Pair3) :
    lightDensity a u (k,q) =
    kernelForm (oddSingle a (lightOffset a k)) (spectatorLine a u k) (lineTranslation a k q) := by
  simp only [lightDensity,kernelForm,lineTranslation,translated_odd ha,
    spectatorLine,add_sub_cancel_right]

theorem odd_line_eq (ha : 0 < a) (u : Charge) (k : Momentum) :
    oddLine a u k = (∫ q, lightDensity a u (k,q)).re := by
  rw [oddLine,oddValue,formValue,← Measure.volume_eq_prod,
    ← (preserving_line_translation a k).integral_comp (embedding_line_translation a k)]
  simp only [translated_odd_density ha]

theorem physical_line_eq (ha : 0 < a) (hb : a < 1) (hs : 0 ≤ σ) (u : Charge)
    {k : Momentum} (hu : SingleDomain (spectatorLine a u k)) :
    Integrable (fun q => singleJoint a σ u (k,q)) ∧
    (∫ q, singleJoint a σ u (k,q)) =
      physicalValue a (lightOffset a k+σ) (spectatorLine a u k) ∧
    (∫ q, ‖singleJoint a σ u (k,q)‖) ≤
      1/(1-a) * ∫ x, ‖x‖*‖spectatorLine a u k x‖^2 := by
  let f := kernelForm (physicalSingle a (lightOffset a k+σ)) (spectatorLine a u k)
  obtain ⟨hi,hv⟩ := physical_total ha hb (add_nonneg (light_offset_nonneg ha k) hs) hu
  rw [← Measure.volume_eq_prod] at hi hv
  let T := lineTranslation a k
  have ht := preserving_line_translation a k
  have he := embedding_line_translation a k
  have hj : Integrable (fun q => f (T q)) := ht.integrable_comp_of_integrable hi
  have hq : Integrable (fun q => (f (T q)).re) := hj.re
  simp_rw [translated_density ha]
  refine ⟨hq,?_,?_⟩
  · rw [physicalValue,formValue,← Measure.volume_eq_prod,← ht.integral_comp he f]
    exact integral_re hj
  have hl : (∫ q, ‖(f (T q)).re‖) ≤ ∫ q, ‖f (T q)‖ :=
    integral_mono hq.norm hj.norm fun q => Complex.abs_re_le_norm _
  exact hl.trans ((ht.integral_comp he (fun q => ‖f q‖)).le.trans hv)

end
end Stability
