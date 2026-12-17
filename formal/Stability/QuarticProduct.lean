import Stability.QuarticEval

/-! Exact multiplication through degree four and an absolute bound
for all higher degrees on the local square. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 1100000

variable (x y : ℝ) (q r : Quartic)

lemma hom_mul_one :
    evalD1 x y (quarticMul q r) = q.a00*evalD1 x y r + evalD1 x y q*r.a00 := by
  simp only [evalD1,quarticMul,Int.cast_add,Int.cast_mul]
  ring

lemma hom_mul_two :
    evalD2 x y (quarticMul q r) =
    q.a00*evalD2 x y r + evalD1 x y q*evalD1 x y r + evalD2 x y q*r.a00 := by
  simp only [evalD2,evalD1,quarticMul,Int.cast_add,Int.cast_mul]
  ring

lemma hom_mul_three :
    evalD3 x y (quarticMul q r) =
    q.a00*evalD3 x y r + evalD1 x y q*evalD2 x y r +
      evalD2 x y q*evalD1 x y r + evalD3 x y q*r.a00 := by
  simp only [evalD3,evalD2,evalD1,quarticMul,Int.cast_add,Int.cast_mul]
  ring

lemma hom_mul_four :
    evalD4 x y (quarticMul q r) =
    q.a00*evalD4 x y r + evalD1 x y q*evalD3 x y r +
      evalD2 x y q*evalD2 x y r + evalD3 x y q*evalD1 x y r + evalD4 x y q*r.a00 := by
  simp only [evalD4,evalD3,evalD2,evalD1,quarticMul,Int.cast_add,Int.cast_mul]
  ring

lemma quartic_tail_identity :
    evalQuartic x y q*evalQuartic x y r - evalQuartic x y (quarticMul q r) =
    evalD1 x y q * evalD4 x y r +
    evalD2 x y q * (evalD3 x y r + evalD4 x y r) +
    evalD3 x y q * (evalD2 x y r + evalD3 x y r + evalD4 x y r) +
    evalD4 x y q * evalRest x y r := by
  simp only [evalQuartic,evalRest,hom_mul_one,hom_mul_two,hom_mul_three,hom_mul_four,
    show (quarticMul q r).a00 = q.a00*r.a00 by rfl,Int.cast_mul]
  ring

theorem quartic_product_bound (p : LocalPoint x y) :
    |evalQuartic x y q*evalQuartic x y r - evalQuartic x y (quarticMul q r)| ≤
      (quarticTail q r : ℝ) := by
  rw [quartic_tail_identity]
  simp only [quarticTail,Int.cast_add,Int.cast_mul]
  exact abs_sum_le (abs_sum_le (abs_sum_le
    (abs_product_le (eval_d1_bound p q) (eval_d4_bound p r))
    (abs_product_le (eval_d2_bound p q) (abs_sum_le (eval_d3_bound p r) (eval_d4_bound p r))))
    (abs_product_le (eval_d3_bound p q) (abs_sum_le
      (abs_sum_le (eval_d2_bound p r) (eval_d3_bound p r)) (eval_d4_bound p r))))
    (abs_product_le (eval_d4_bound p q) (eval_rest_bound p r))

end
end Stability
