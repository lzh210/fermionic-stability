import Stability.Quartic
import Mathlib.Tactic

/-! Evaluation on the unit square in local coordinates. The scale
of the coefficients is retained until the last step. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 670000

structure LocalPoint (x y : ℝ) : Prop where
  x_bound : |x| ≤ 1
  y_bound : |y| ≤ 1

def evalD1 (x y : ℝ) (q : Quartic) : ℝ := q.a10*x+q.a01*y
def evalD2 (x y : ℝ) (q : Quartic) : ℝ := q.a20*x^2+q.a11*x*y+q.a02*y^2
def evalD3 (x y : ℝ) (q : Quartic) : ℝ :=
  q.a30*x^3+q.a21*x^2*y+q.a12*x*y^2+q.a03*y^3
def evalD4 (x y : ℝ) (q : Quartic) : ℝ :=
  q.a40*x^4+q.a31*x^3*y+q.a22*x^2*y^2+q.a13*x*y^3+q.a04*y^4
def evalRest (x y : ℝ) (q : Quartic) := evalD1 x y q + evalD2 x y q + evalD3 x y q + evalD4 x y q
def evalQuartic (x y : ℝ) (q : Quartic) := (q.a00:ℝ)+evalRest x y q

variable {x y a b c d : ℝ}

lemma abs_sum_le (ha : |a| ≤ c) (hb : |b| ≤ d) : |a+b| ≤ c+d :=
  (abs_add_le _ _).trans (add_le_add ha hb)

lemma abs_product_le (ha : |a| ≤ c) (hb : |b| ≤ d) : |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma abs_times_unit (a : ℝ) (hx : |x| ≤ 1) : |a*x| ≤ |a| :=
  (abs_product_le (le_refl |a|) hx).trans_eq (mul_one _)

lemma pow_in_unit (hx : |x| ≤ 1) (n : ℕ) : |x^n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

lemma mag_cast (a : ℤ) : ((a.natAbs:ℤ):ℝ) = |(a:ℝ)| := by simp

lemma eval_d1_bound (p : LocalPoint x y) (q : Quartic) :
    |evalD1 x y q| ≤ (quarticD1 q : ℝ) := by
  simp only [evalD1,quarticD1,Int.cast_add,mag_cast]
  exact abs_sum_le (abs_times_unit _ p.x_bound) (abs_times_unit _ p.y_bound)

lemma eval_d2_bound (p : LocalPoint x y) (q : Quartic) :
    |evalD2 x y q| ≤ (quarticD2 q : ℝ) := by
  simp only [evalD2,quarticD2,Int.cast_add,mag_cast]
  refine abs_sum_le (abs_sum_le (abs_times_unit _ (pow_in_unit p.x_bound _)) ?_)
    (abs_times_unit _ (pow_in_unit p.y_bound _))
  exact (abs_times_unit _ p.y_bound).trans (abs_times_unit _ p.x_bound)

lemma eval_d3_bound (p : LocalPoint x y) (q : Quartic) :
    |evalD3 x y q| ≤ (quarticD3 q : ℝ) := by
  simp only [evalD3,quarticD3,Int.cast_add,mag_cast]
  refine abs_sum_le (abs_sum_le (abs_sum_le (abs_times_unit _ (pow_in_unit p.x_bound _)) ?_)
    ?_) (abs_times_unit _ (pow_in_unit p.y_bound _))
  · exact (abs_times_unit _ p.y_bound).trans (abs_times_unit _ (pow_in_unit p.x_bound _))
  exact (abs_times_unit _ (pow_in_unit p.y_bound _)).trans (abs_times_unit _ p.x_bound)

lemma eval_d4_bound (p : LocalPoint x y) (q : Quartic) :
    |evalD4 x y q| ≤ (quarticD4 q : ℝ) := by
  simp only [evalD4,quarticD4,Int.cast_add,mag_cast]
  refine abs_sum_le (abs_sum_le (abs_sum_le (abs_sum_le
    (abs_times_unit _ (pow_in_unit p.x_bound _)) ?_) ?_) ?_)
    (abs_times_unit _ (pow_in_unit p.y_bound _))
  · exact (abs_times_unit _ p.y_bound).trans (abs_times_unit _ (pow_in_unit p.x_bound _))
  · exact (abs_times_unit _ (pow_in_unit p.y_bound _)).trans
      (abs_times_unit _ (pow_in_unit p.x_bound _))
  exact (abs_times_unit _ (pow_in_unit p.y_bound _)).trans (abs_times_unit _ p.x_bound)

lemma eval_rest_bound (p : LocalPoint x y) (q : Quartic) :
    |evalRest x y q| ≤ (quarticRest q : ℝ) := by
  simp only [evalRest,quarticRest,Int.cast_add]
  exact abs_sum_le (abs_sum_le (abs_sum_le (eval_d1_bound p q) (eval_d2_bound p q))
    (eval_d3_bound p q)) (eval_d4_bound p q)

lemma eval_quartic_bound (p : LocalPoint x y) (q : Quartic) :
    |evalQuartic x y q| ≤ (quarticSize q : ℝ) := by
  simp only [evalQuartic,quarticSize,quarticD0,Int.cast_add,mag_cast]
  exact abs_sum_le (le_refl _) (eval_rest_bound p q)

lemma eval_affine (x y : ℝ) (a b c : ℤ) :
    evalQuartic x y (quarticAffine a b c) = a+(b*x+c*y) := by
  simp [evalQuartic,evalRest,evalD1,evalD2,evalD3,evalD4,quarticAffine]

lemma eval_quartic_add (x y : ℝ) (q r : Quartic) :
    evalQuartic x y (quarticAdd q r) = evalQuartic x y q + evalQuartic x y r := by
  simp only [evalQuartic,evalRest,evalD1,evalD2,evalD3,evalD4,quarticAdd,Int.cast_add]
  ring

lemma eval_quartic_sub (x y : ℝ) (q r : Quartic) :
    evalQuartic x y (quarticSub q r) = evalQuartic x y q - evalQuartic x y r := by
  simp only [evalQuartic,evalRest,evalD1,evalD2,evalD3,evalD4,quarticSub,Int.cast_sub]
  ring

end
end Stability
