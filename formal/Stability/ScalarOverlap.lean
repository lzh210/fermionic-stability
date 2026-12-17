import Stability.StripBound

/-! Scalar form of the spatial moments. In the linear contribution
the mass difference eliminates the divided difference of the arctangent. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def atanF (x : ℝ) := if x = 0 then 1 else arctan (√x)/√x

def scalarLinear (L : LinearPrice) (m n t D v : ℝ) :=
  let y := atanF (D/(m+n)^2)
  ((L.flat+L.quad*(t-(m^2+n^2)/2))*y-L.quad*v/2*(1-y))/(m+n)

def scalarInverse (m n D A E : ℝ) :=
  let H := m*E+n*A
  atanF (A*E*(D+(m+n)^2)/H^2-1)/H

def MassSlope (p q : Momentum) (m n v : ℝ) : Prop :=
  (‖p‖^2-‖q‖^2)*(m-n)*(m+n) = v*‖p-q‖^2

variable {m n d v : ℝ} {p q : Momentum}

@[simp] lemma atan_f_zero : atanF 0 = 1 := by simp [atanF]

lemma scalar_quot (hd : 0 ≤ d) {w : ℝ} (hw : 0 < w) :
    atanQuot d (1/w) = atanF (d^2/w^2)/w := by
  by_cases h : d = 0
  · simp [h,atanQuot]
  rw [atanQuot,if_neg h,atanF,if_neg (by positivity),Real.sqrt_div (by positivity),
    Real.sqrt_sq hd,Real.sqrt_sq hw.le,show d*(1/w)=d/w by ring]
  field_simp

lemma slope_remove (hm : 0 < m) (hn : 0 < n) (hv : MassSlope p q m n v) :
    (‖p‖^2-‖q‖^2)*(m-n)*angleDrop m n ‖p-q‖ =
      v/(m+n)*(1-atanF (‖p-q‖^2/(m+n)^2)) := by
  by_cases h : p = q
  · simp [h]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [angleDrop,if_neg hd.ne',scalar_quot hd.le (add_pos hm hn),
    mul_div_cancel₀ _ (add_pos hm hn).ne']
  unfold MassSlope at hv
  field_simp
  linear_combination (1-atanF (‖p-q‖^2/(m+n)^2))*hv

theorem scalar_linear_identity (L : LinearPrice)
    (hm : 0 < m) (hn : 0 < n) (hv : MassSlope p q m n v) :
    L.flat*overlap0 m n ‖p-q‖ + L.quad*overlap2 p q m n =
    2*π^2*scalarLinear L m n ⟪p,q⟫ (‖p-q‖^2) v - L.quad*π^2*(m+n) := by
  rw [overlap2,slope_remove hm hn hv,overlap0,scalar_quot (norm_nonneg _) (add_pos hm hn)]
  unfold scalarLinear
  ring

lemma kelvin_cross (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    (‖invPole p m-invPole q n‖^2+(invWidth p m+invWidth q n)^2) *
    (invScale p m * invScale q n) = ‖p-q‖^2+(m+n)^2 := by
  have ha := inv_scale_pos p hm
  have hb := inv_scale_pos q hn
  rw [invPole,invPole,invWidth,invWidth,norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le),Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  unfold invScale
  ring

lemma kelvin_ratio (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    ‖invPole p m-invPole q n‖^2/(invWidth p m+invWidth q n)^2 =
      invScale p m*invScale q n*(‖p-q‖^2+(m+n)^2)/
       (m*invScale q n+n*invScale p m)^2-1 := by
  have ha := inv_scale_pos p hm
  have hb := inv_scale_pos q hn
  have hi : 0 < invWidth p m+invWidth q n := add_pos (inv_width_pos p hm) (inv_width_pos q hn)
  have he : m*invScale q n+n*invScale p m =
      (invScale p m*invScale q n)*(invWidth p m+invWidth q n) := by
    rw [invWidth,invWidth]; field_simp
  rw [← kelvin_cross p q hm hn,he]
  field_simp
  ring

theorem scalar_inverse_identity (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    overlapNeg p q m n =
    2*π^2*scalarInverse m n (‖p-q‖^2) (invScale p m) (invScale q n) := by
  have ha := inv_scale_pos p hm
  have hb := inv_scale_pos q hn
  rw [overlapNeg,overlap0,scalar_quot (norm_nonneg _)
    (add_pos (inv_width_pos p hm) (inv_width_pos q hn)),kelvin_ratio p q hm hn]
  have he : invWidth p m+invWidth q n =
      (m*invScale q n+n*invScale p m)/(invScale p m*invScale q n) := by
    rw [invWidth,invWidth]; field_simp
  rw [he,scalarInverse]
  field_simp

end
end Stability
