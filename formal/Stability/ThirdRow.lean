import Stability.SingleRows

/-! The arctangent expression for degree three and the trace after removal
of degree one. No ordering of Legendre modes is assumed in these comparisons. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 1200000

def atanAux (t : ℝ) := t^3*(2*t^2+5)/(15*(1+t^2))-(t-arctan t)
def thirdExpr (t : ℝ) := (1+5/(3*t^2))*(t-arctan t)-5*t/9
def hThree (r x : ℝ) := thirdExpr (r*x)/rowScale r
def rowTrace (r x : ℝ) := (r*x)^2*arctan (r*x)/rowScale r
def costThree (x : ℝ) := 28*x^3/100

lemma atan_aux_derivative (t : ℝ) :
    HasDerivAt atanAux (2*t^6/(5*(1+t^2)^2)) t := by
  have h := hasDerivAt_id' t
  have hv := ((h.pow 3).mul (((h.pow 2).const_mul 2).add_const 5)).div
    (((h.pow 2).const_add 1).const_mul 15) (by dsimp; positivity)
  unfold atanAux
  convert hv.sub (h.sub (hasDerivAt_arctan t)) using 1
  norm_num
  field_simp
  ring

lemma atan_aux_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ atanAux t := by
  have hm : Monotone atanAux := monotone_of_deriv_nonneg
    (fun s => (atan_aux_derivative s).differentiableAt)
    (fun s => by rw [(atan_aux_derivative s).deriv]; positivity)
  simpa [atanAux] using hm ht

lemma third_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt thirdExpr (10*atanAux t/(3*t^3)) t := by
  have h := hasDerivAt_id' t
  have hd := (hasDerivAt_const t (5:ℝ)).div ((h.pow 2).const_mul 3) (by dsimp; positivity)
  have he := ((hd.const_add 1).mul (h.sub (hasDerivAt_arctan t))).sub
    ((h.const_mul 5).div_const 9)
  unfold thirdExpr
  convert he using 1
  norm_num [atanAux]
  field_simp
  ring

theorem third_monotone : MonotoneOn thirdExpr (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (f' := fun t => 10*atanAux t/(3*t^3))
  · exact fun _ ht => (third_derivative ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (third_derivative (interior_subset ht)).hasDerivWithinAt
  intro t ht
  have hp : 0 < t := interior_subset ht
  have ha := atan_aux_nonneg hp.le
  positivity

lemma third_den_pos {x : ℝ} (hx : 0 ≤ x) : 0 < intEval degreeThreeDen x := by
  norm_num [degreeThreeDen,intEval]
  positivity

theorem third_atan_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2562/1000*x-arctan (2562/1000*x) ≤
      intEval degreeThreeNum x/intEval degreeThreeDen x := by
  let D := atanDifference degreeThreeNum degreeThreeDen (2562/1000) 1
  have hd (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : HasDerivAt D
      (intEval degreeThreeTest z/discDen degreeThreeDen 1000000000 (2562/1000) z) z := by
    have hh := atan_derivative degreeThreeNum degreeThreeDen
      (by norm_num : (0:ℝ)<1000000000) (by norm_num : (0:ℝ)<1) (r := 2562/1000)
      (third_den_pos hz.1)
    rw [degreeThreeTest,disc_int]
    norm_num [D] at hh ⊢
    exact hh
  have hm : MonotoneOn D (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun z => intEval degreeThreeTest z/discDen degreeThreeDen 1000000000 (2562/1000) z)
    · exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt
    intro z hz
    apply div_nonneg (three_poly_nonneg (interior_subset hz))
    unfold discDen
    positivity
  have he := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
  have hl : D 0 = 0 := by norm_num [D,atanDifference,degreeThreeNum,degreeThreeDen,intEval]
  rw [hl] at he
  simpa [D,atanDifference] using he

lemma third_factored (x : ℝ) :
    let u := (2562/1000)*x
    let g := rowG x
    let z := costThree x
    (intEval degreeThreeNum x =
        250000000000*(3*u^2*(5*u*(g+z)/9+(1363/1000)*z*g))) ∧
    (intEval degreeThreeDen x = 250000000000*((3*u^2+5)*(g+z))) := by
  norm_num [degreeThreeNum,degreeThreeDen,intEval,rowG,costThree]
  constructor <;> ring

lemma third_cap {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    thirdExpr (2562/1000*x) ≤ (1363/1000)*(costThree x*rowG x/(rowG x+costThree x)) := by
  obtain ⟨hn,hd⟩ := third_factored x
  have h := third_atan_bound ⟨hx.1.le,hx.2⟩
  rw [le_div_iff₀ (third_den_pos hx.1.le),hn,hd] at h
  have hp := hx.1
  have hg : 0 < rowG x := by unfold rowG; positivity
  have hv : 0 < costThree x := by unfold costThree; positivity
  unfold thirdExpr
  field_simp
  rw [show 2562/1000*x=2562*x/1000 by ring] at h
  linarith

theorem third_comparison {r x : ℝ} (hr : 0 < r) (he : row r = 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    hThree r x ≤ costThree x * rowG x/(rowG x+costThree x) := by
  rcases hx.1.eq_or_lt with hz|hp
  · subst x
    norm_num [hThree,thirdExpr,costThree]
  obtain ⟨hc,hr',_⟩ := row_scale_bounds hr he
  have hC : 0 < rowScale r := by linarith
  have h₁ := third_monotone (show r*x ∈ Ioi (0:ℝ) from mul_pos hr hp)
    (show (2562/1000)*x ∈ Ioi (0:ℝ) from mul_pos (by norm_num) hp)
    (mul_le_mul_of_nonneg_right hr' hp.le)
  have h₂ := third_cap ⟨hp,hx.2⟩
  rw [hThree,div_le_iff₀ hC,mul_comm _ (rowScale r)]
  apply (h₁.trans h₂).trans
  apply mul_le_mul_of_nonneg_right hc
  unfold costThree rowG
  positivity

theorem degree_three_cost {r x : ℝ} (hr : 0 < r) (he : row r = 1)
    (hx : x ∈ Icc (0:ℝ) 1) : hThree r x/(1-hThree r x/rowG x) ≤ 28*x^3/100 := by
  have hp := hx.1
  exact scalar_row_cost (by unfold rowG; positivity) (by positivity) (third_comparison hr he hx)

end
end Stability

