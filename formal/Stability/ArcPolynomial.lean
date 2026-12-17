import Stability.ArcWeight

/-! A rational degree-twelve polynomial with an exact Chebyshev
differential residual. The auxiliary polynomial U verifies the bound
on T by an identity of integer polynomials. -/
open Real Set Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 1200000

def arcT (x : ℝ) :=
  13*x-364*x^3+2912*x^5-9984*x^7+16640*x^9-13312*x^11+4096*x^13
def arcU (x : ℝ) :=
  1-84*x^2+1120*x^4-5376*x^6+11520*x^8-11264*x^10+4096*x^12

def arcCoefficients : List ℝ :=
  [701031028462/579747993825,916929918376/1739243981475,485132086496/1739243981475,
   4381161344/27607047325,18124404736/193249331275,32890157056/579747993825,
   6731624448/193249331275,71917568/3312845679,229769216/16564228395,
   45613056/5521409465,41943040/9938537037,4194304/903503367,33554432/7529194725]
def arcEps : ℝ := 1/579168825

def arcEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a::l, y => a+y*arcEval l y

def arcDiff : List ℝ → ℝ → ℝ
  | [], _ => 0
  | _::l, y => arcEval l y+y*arcDiff l y

def arcPoly (u : ℝ) := arcEval arcCoefficients (1/2-u)
def arcGrad (u : ℝ) := arcDiff arcCoefficients (1/2-u)

lemma arc_eval_deriv (l : List ℝ) (y : ℝ) : HasDerivAt (arcEval l) (arcDiff l y) y := by
  induction l with
  | nil => exact hasDerivAt_const y 0
  | cons a l ih =>
    simpa only [one_mul,arcDiff] using (((hasDerivAt_id' y).mul ih).const_add a)

lemma arc_poly_deriv (u : ℝ) : HasDerivAt arcPoly (-arcGrad u) u := by
  simpa only [mul_neg,mul_one] using (arc_eval_deriv arcCoefficients (1/2-u)).comp u
    ((hasDerivAt_id' u).const_sub (1/2))

lemma arc_t_bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : |arcT (2*u-1)| ≤ 1 := by
  have he (x : ℝ) : 1-arcT x^2 = (1-x^2)*arcU x^2 := by unfold arcT arcU; ring
  have ha : 0 ≤ 1-(2*u-1)^2 := by nlinarith
  have h : 0 ≤ 1-arcT (2*u-1)^2 := (he _).symm ▸ mul_nonneg ha (sq_nonneg _)
  exact (sq_le_sq.mp (by linarith : arcT (2*u-1)^2 ≤ (1:ℝ)^2)).trans_eq (abs_one)

lemma arc_poly_residual (u : ℝ) :
    u * arcPoly u + (1-u^2) * arcGrad u = 1+arcEps*arcT (2*u-1) := by
  simp only [arcPoly,arcGrad,arcEps,arcCoefficients,arcEval,arcDiff,arcT]
  ring

lemma arc_poly_end : |1-arcPoly 1| ≤ arcEps := by
  have h := arc_poly_residual 1
  norm_num [arcT,arcEps] at h ⊢
  rw [abs_le]; constructor <;> linarith

end
end Stability
