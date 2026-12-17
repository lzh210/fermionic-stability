import Stability.SpatialScale

/-! Normalized formulas for the single-exchange link and two-point
pair evaluation kernel. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 770000

def spatialPole (c : ℝ) (h z : Momentum) := c • (z-h)
def spatialWidth (c w : ℝ) (h z : Momentum) := jacK c * spatialD w (z-h)
def spatialLink (c w : ℝ) (h z : Momentum) :=
  propDiff (spatialPole c h z) (spatialWidth c w h z)

def gramCoef (v s A B : ℝ) :=
  (s/(A^2+B^2-2*v^2*s^2)+1/(v*(A+B)))/(A*B)
def spatialGram (c w s : ℝ) (h u v : Momentum) :=
  gramCoef (jacV c) s (spatialD w (u-h)) (spatialD w (v-h))

variable {c R w s : ℝ} {k h : Momentum}

lemma spatial_width_pos (hc : 0 < c) (hc' : c < 1) (hw : 0 < w) (h z : Momentum) :
    0 < spatialWidth c w h z := mul_pos (jac_k_pos hc hc') (spatial_d_pos hw _)

lemma spatial_propagator (hS : SliceScale c R w k h) (x t : Momentum) :
    singleKernel c (lightOffset c k) (R • x,R • t) =
      propagator (c • t) (jacK c * spatialD w t) x / (2*π^2*R^2) := by
  have he : singleSquare c (R • x,R • t)+lightOffset c k =
      R^2 * propDen (c • t) (jacK c * spatialD w t) x := by
    simp only [singleSquare,propDen,hS.offset,norm_sub_sq_real,norm_smul,
      real_inner_smul_left,real_inner_smul_right,Real.norm_eq_abs,mul_pow,sq_abs,
      spatial_d_sq,jac_k_sq hS.pos hS.small]
    ring
  rw [singleKernel,he,propagator]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem spatial_exchange_link (hS : SliceScale c R w k h) (x z : Momentum) :
    exchangeLink c (k,spatialP c R k x) (R • z) =
      spatialLink c w h z x/(4*π^2*R^2) := by
  simp only [exchangeLink,spatial_link_vector hS,← translated_odd hS.pos,
    spatialP,sub_add_cancel,oddSingle,reflectedKernel,inversion_apply,
    ← smul_neg,spatial_propagator hS]
  simp only [spatialLink,spatialPole,spatialWidth,propDiff,spatialD,smul_neg,norm_neg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma out_kernel_diag (ω : ℝ) (x y : Momentum) :
    outKernel ω x y =
    (1/(pairDiagonal ω x^2+pairDiagonal ω y^2-2*ω^2)+1/(ω*(pairDiagonal ω x+pairDiagonal ω y))) /
      (2*π^2*(pairDiagonal ω x*pairDiagonal ω y)) := by
  rw [outKernel,evalKernel,columnKernel,pairKernel,pair_diagonal_sq,pair_diagonal_sq]
  rw [show ‖x‖^2+2*ω^2+(‖y‖^2+2*ω^2)-2*ω^2=‖x‖^2+‖y‖^2+2*ω^2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma gram_scale (A B v T : ℝ) (hs : 0 < s) :
    (1/((T*A)^2+(T*B)^2-2*(T*v*s)^2)+1/(T*v*s*(T*A+T*B))) /
      (2*π^2*(T*A*(T*B))) =
    gramCoef v s A B / (2*π^2*T^4*s) := by
  rw [show (T*A)^2+(T*B)^2-2*(T*v*s)^2=T^2*(A^2+B^2-2*v^2*s^2) by ring,
    show T*v*s*(T*A+T*B)=T^2*s*(v*(A+B)) by ring]
  rw [gramCoef]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

lemma spatial_out (hS : SliceScale c R w k h) (hs : 0 < s) (u v : Momentum)
    (hu : ‖u‖ = s) (hv : ‖v‖ = s) :
    outKernel (jacK c*R*jacV c*s) (complementQ c k (R • u)) (complementQ c k (R • v)) =
      spatialGram c w s h u v / (2*π^2*(jacK c*R)^4*s) := by
  have he (x : Momentum) (hx : ‖x‖ = s) :
      pairDiagonal (jacK c*R*jacV c*s) (complementQ c k (R • x)) =
        jacK c*R*spatialD w (x-h) := by
    simpa only [spatial_center hS,hx] using spatial_pair hS x
  rw [out_kernel_diag,he u hu,he v hv,spatialGram,gram_scale _ _ _ _ hs]

end
end Stability
