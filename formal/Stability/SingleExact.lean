import Stability.OddSchur
import Stability.SingleRows

/-! The directional test with constant radial weight includes a
spectator energy m. The row reduces exactly to the trimer integral. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 850000

lemma unit_row_weight : RowWeight (fun _ => 1) :=
  ⟨measurable_const,fun _ => one_pos,fun _ => le_rfl⟩

def singleD (c m : ℝ) (x : Momentum) := √((1-c^2)*‖x‖^2+m)
def singleX (c m : ℝ) (x : Momentum) := √(1-c^2)*‖x‖/singleD c m x
def singlePrice (c m : ℝ) (x : Momentum) := singleD c m x * hOne (tangent c) (singleX c m x)

variable {c m R : ℝ} {x : Momentum}

lemma directed_scale (hx : x ≠ 0) (hR : 0 < R) (he : R^2 = ‖x‖^2+m) (c : ℝ)
    (z : Momentum) :
    directed c m (fun _ => 1) (direction x) x (R • (-z)) =
      1/(2*π^2*R^4) * trimerRowDensity (c*‖x‖/R) (direction x) z := by
  have hp := norm_pos_iff.mpr hx
  have hd : singleSquare c (x,R • (-z))+m =
      R^2 * rowDenom (c*‖x‖/R) (direction x) z := by
    simp only [singleSquare,rowDenom,direction,real_inner_smul_left,real_inner_smul_right,
      inner_neg_right,norm_smul,Real.norm_of_nonneg hR.le,norm_neg]
    field_simp
    linarith
  rw [directed,singleKernel,hd,trimerRowDensity,norm_smul,Real.norm_of_nonneg hR.le,norm_neg,
    real_inner_smul_right,inner_neg_right]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,← inv_pow]
  field_simp

lemma dir_row_scale (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    (hx : x ≠ 0) (hR : 0 < R) (he : R^2 = ‖x‖^2+m) :
    dirRow c m (fun _ => 1) x =
      ‖x‖^2/R*√(1-(c*‖x‖/R)^2)*angularNorm (c*‖x‖/R) := by
  let a := c*‖x‖/R
  have hp := norm_pos_iff.mpr hx
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := (div_lt_one hR).mpr ((mul_lt_of_lt_one_left hp hc').trans_le (by nlinarith))
  let f := directed c m (fun _ => 1) (direction x) x
  have hv : (∫ z, f (R • (-z))) = |(R^(Module.finrank ℝ Momentum))|⁻¹ * ∫ y, f y := by
    rw [integral_neg_eq_self (fun z => f (R • z)) volume,Measure.integral_comp_smul,smul_eq_mul,abs_inv]
  unfold f at hv
  simp_rw [directed_scale hx hR he c] at hv
  rw [integral_const_mul,vector_row_identity ha hb (norm_direction hx),
    finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (by positivity)] at hv
  rw [dirRow,div_one]
  unfold a at hv
  field_simp at hv ⊢
  exact hv.symm

lemma norm_closed {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    angularNorm a = 2/(π*a^2)*(tangent a-arctan (tangent a)) := by
  have h : 0 < 1-a^2 := by nlinarith
  rw [angularNorm,degree_one_integral ha hb,arcsin_eq_arctan
    (show a ∈ Ioo (-(1:ℝ)) 1 from ⟨by linarith,hb⟩),tangent]
  field_simp

lemma row_scale_tangent (hc : 0 < c) (hc' : c < 1) :
    rowScale (tangent c) = π*c^2/2 := by
  have hp : 0 < 1-c^2 := by nlinarith
  rw [rowScale,tangent,div_pow,Real.sq_sqrt hp.le]
  field_simp
  ring

theorem dir_row_exact (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hx : x ≠ 0) :
    dirRow c m (fun _ => 1) x = singlePrice c m x := by
  let R := √(‖x‖^2+m)
  have hp := norm_pos_iff.mpr hx
  have hR : 0 < R := by unfold R; positivity
  have he : R^2 = ‖x‖^2+m := Real.sq_sqrt (by positivity)
  have hκ : 0 < 1-c^2 := by nlinarith
  have ha : 0 < c*‖x‖/R := by positivity
  have hb : c*‖x‖/R < 1 := (div_lt_one hR).mpr ((mul_lt_of_lt_one_left hp hc').trans_le (by nlinarith))
  have hd : √(1-(c*‖x‖/R)^2) = singleD c m x/R := by
    have hi : 1-(c*‖x‖/R)^2 = ((1-c^2)*‖x‖^2+m)/R^2 := by field_simp; linarith
    rw [hi,singleD,Real.sqrt_div (by positivity),Real.sqrt_sq hR.le]
  have hd' : 0 < singleD c m x := by unfold singleD; positivity
  have ht : tangent (c*‖x‖/R) = tangent c*singleX c m x := by
    rw [tangent,hd,tangent,singleX]
    field_simp
  rw [dir_row_scale hc hc' hm hx hR he,hd,norm_closed ha hb,ht,singlePrice,
    hOne,row_scale_tangent hc hc']
  field_simp

end
end Stability
