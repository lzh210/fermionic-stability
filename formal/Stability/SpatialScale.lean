import Stability.PropMoments

/-! Spatial dilation of the spectator integral. R is a length in
momentum space, and w is the dimensionless spectator radius. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

def jacK (c : ℝ) := √(1-c^2)
def jacU (c : ℝ) := √(2*(c/(1+c)))
def jacV (c : ℝ) := √(c*(1-c))/jacK c
def jacRatio (c : ℝ) := jacU c/jacK c
def jacB (c : ℝ) := 1/((1+c)*jacRatio c)
def spatialD (w : ℝ) (x : Momentum) := √(w^2+‖x‖^2)
def spatialP (c R : ℝ) (k x : Momentum) := R • x-lightShift c k

structure SliceScale (c R w : ℝ) (k h : Momentum) : Prop where
  pos : 0 < c
  small : c < 1
  radius : 0 < R
  width : 0 < w
  offset : lightOffset c k = (jacK c*R)^2*w^2
  shift : R • h = k-lightShift c k

variable {c R w : ℝ} {k h : Momentum}

lemma jac_k_pos (hc : 0 < c) (hc' : c < 1) : 0 < jacK c :=
  sqrt_pos.mpr (by nlinarith)
lemma jac_k_sq (hc : 0 < c) (hc' : c < 1) : jacK c ^2 = 1-c^2 :=
  sq_sqrt (by nlinarith)
lemma jac_u_pos (hc : 0 < c) : 0 < jacU c := by unfold jacU; positivity
lemma jac_u_sq (hc : 0 < c) : jacU c ^2 = 2*(c/(1+c)) :=
  sq_sqrt (by positivity)
lemma jac_v_pos (hc : 0 < c) (hc' : c < 1) : 0 < jacV c :=
  div_pos (sqrt_pos.mpr (mul_pos hc (sub_pos.mpr hc'))) (jac_k_pos hc hc')
lemma jac_ratio_pos (hc : 0 < c) (hc' : c < 1) : 0 < jacRatio c :=
  div_pos (jac_u_pos hc) (jac_k_pos hc hc')
lemma jac_b_pos (hc : 0 < c) (hc' : c < 1) : 0 < jacB c :=
  one_div_pos.mpr (mul_pos (by positivity) (jac_ratio_pos hc hc'))

lemma jac_cancellation (hc : 0 < c) (hc' : c < 1) :
    jacK c * jacRatio c = jacU c := by
  rw [jacRatio,mul_div_cancel₀ _ (jac_k_pos hc hc').ne']

lemma slice_scale_of_radius (hc : 0 < c) (hc' : c < 1) (hR : 0 < R) (hw : 0 < w)
    (he : jacRatio c*‖k‖ = R*w) :
    SliceScale c R w k (((1+c)*R)⁻¹ • k) := by
  refine ⟨hc,hc',hR,hw,?_,?_⟩
  · rw [lightOffset,← jac_u_sq hc,← mul_pow,← mul_pow,← jac_cancellation hc hc',
      mul_assoc,he,mul_assoc]
  rw [lightShift,smul_smul,show R*((1+c)*R)⁻¹=1-c/(1+c) by field_simp; ring,
    sub_smul,one_smul]

lemma spatial_d_pos (hw : 0 < w) (x : Momentum) : 0 < spatialD w x := by
  unfold spatialD; positivity
lemma spatial_d_sq (w : ℝ) (x : Momentum) : spatialD w x ^2 = w^2+‖x‖^2 :=
  sq_sqrt (by positivity)

lemma spatial_diagonal (hS : SliceScale c R w k h) (x : Momentum) :
    homD c (k,spatialP c R k x) = (jacK c*R)*spatialD w x := by
  have hr := hS.radius
  have hj := jac_k_pos hS.pos hS.small
  simp only [homD,← shifted_D hS.pos,spatialP,sub_add_cancel]
  rw [singleD,hS.offset,norm_smul,Real.norm_of_nonneg hr.le,mul_pow,← jac_k_sq hS.pos hS.small]
  rw [spatialD]
  conv_rhs => lhs; rw [← sqrt_sq (mul_pos hj hr).le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring

lemma spatial_center (hS : SliceScale c R w k h) (x : Momentum) :
    centerOmega c 0 (R • x) = jacK c * R * jacV c * ‖x‖ := by
  have hj := jac_k_pos hS.pos hS.small
  rw [centerOmega,norm_smul,Real.norm_of_nonneg hS.radius.le,zero_div,add_zero,
    Real.sqrt_mul (mul_nonneg hS.pos.le (sub_nonneg.mpr hS.small.le)),
    Real.sqrt_sq (mul_nonneg hS.radius.le (norm_nonneg x)),jacV]
  field_simp

lemma spatial_omega (hS : SliceScale c R w k h) (x : Momentum) :
    internalOmega c (k,spatialP c R k x) = jacK c * R * jacV c * ‖x+h‖ := by
  have he : k+spatialP c R k x = R • (x+h) := by
    rw [spatialP,smul_add,hS.shift]; module
  change centerOmega c 0 (k+spatialP c R k x) = _
  rw [he,spatial_center hS]

lemma spatial_link_vector (hS : SliceScale c R w k h) (z : Momentum) :
    R • z-k = spatialP c R k (z-h) := by
  rw [spatialP,smul_sub,hS.shift]
  module

lemma spatial_pair (hS : SliceScale c R w k h) (z : Momentum) :
    pairDiagonal (centerOmega c 0 (R • z)) (complementQ c k (R • z)) =
      jacK c * R * spatialD w (z-h) := by
  have he : pairChange c (R • z,complementQ c k (R • z)) = (k,R • z-k) := by
    rw [pair_change_apply,complementQ]
    congr 1 <;> module
  rw [← pair_change_D hS.pos hS.small,he,spatial_link_vector hS,spatial_diagonal hS]

end
end Stability
