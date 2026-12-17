import Stability.ScaleLink

/-! Exact scaling of the pair-center intensity and the Cauchy multiplier. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

def spatialQuad (c w s : ℝ) (h z x : Momentum) :=
  twoGram (spatialLink c w h z x) (spatialLink c w h (-z) x)
    (spatialGram c w s h z z) (spatialGram c w s h z (-z)) (spatialGram c w s h (-z) (-z))

variable {c R w s : ℝ} {k h z : Momentum}

lemma double_gram_scale (a b A B C K R s : ℝ) :
    twoGram (a/(4*π^2*R^2)/2) (b/(4*π^2*R^2)/2)
      (A/(2*π^2*(K*R)^4*s)) (B/(2*π^2*(K*R)^4*s)) (C/(2*π^2*(K*R)^4*s)) =
    twoGram a b A B C / (128*π^6*K^4*R^8*s) := by
  simp only [twoGram,div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

theorem spatial_intensity (hS : SliceScale c R w k h) (hs : 0 < s) (hz : ‖z‖ = s) (x : Momentum) :
    intensity c (k,spatialP c R k x) (R • z) =
    spatialQuad c w s h z x / (128*π^6*jacK c^4*R^8*s) := by
  have hm : ‖-z‖ = s := (norm_neg z).trans hz
  simp only [intensity,← smul_neg,spatial_exchange_link hS,outGram,
    spatial_center hS,hz]
  rw [spatial_out hS hs z z hz hz,spatial_out hS hs z (-z) hz hm,
    spatial_out hS hs (-z) (-z) hm hm,spatialQuad,double_gram_scale]

lemma spatial_quad_nonneg (hS : SliceScale c R w k h) (hs : 0 < s)
    (hz : ‖z‖ = s) (x : Momentum) : 0 ≤ spatialQuad c w s h z x := by
  have hj := jac_k_pos hS.pos hS.small
  have hr := hS.radius
  have hn : R • z ≠ 0 := smul_ne_zero hr.ne' (norm_pos_iff.mp (hz.symm ▸ hs))
  have hi := intensity_nonneg hS.pos hS.small hn (k,spatialP c R k x)
  rw [spatial_intensity hS hs hz,le_div_iff₀ (by positivity),zero_mul] at hi
  exact hi

lemma spatial_multiplier (ρ : ℝ) (hR : 0 < R) (hw : jacRatio c*‖k‖ = R*w) (hz : ‖z‖ = s) :
    centerMultiplier (ρ*jacRatio c) k (R • z) =
      2*π^2*R^3*s^2*(s^2+ρ^2*w^2)/(ρ*w) := by
  rw [centerMultiplier,centerMass,mul_assoc ρ,hw,norm_smul,Real.norm_of_nonneg hR.le,hz]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end
end Stability
