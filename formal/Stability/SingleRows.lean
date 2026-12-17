import Stability.RowPolys
import Stability.Critical

/-! Direct bounds on the heavy Schur ratios. In degree one the proof
uses the exact critical equation at x = 1, with no positive error term. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 1000000

def rowScale (r : ℝ) := π*r^2/(2*(1+r^2))
def hOne (r x : ℝ) := (r*x-arctan (r*x))/rowScale r
def rowG (x : ℝ) := (37+3*x^2)/40
def costOne (x : ℝ) :=
  x^3*(4115+3060*x^2)/((1-x^2)*(1000+4280*x^2))

lemma root_r_bound {r : ℝ} (hr : 0 < r) (he : row r = 1) :
    r ∈ Icc low high := by
  constructor
  · by_contra! h
    exact row_low.not_ge (he ▸ row_strict.monotoneOn hr (by norm_num [mem_Ioi,low]) h.le)
  · by_contra! h
    have hh := row_strict.monotoneOn (by norm_num [mem_Ioi,high]) hr h.le
    linarith [row_high]

lemma row_scale_bounds {r : ℝ} (hr : 0 < r) (he : row r = 1) :
    (1363/1000 ≤ rowScale r) ∧ (r ≤ 2562/1000) ∧
    (100000*r^2 ∈ Icc (656234:ℝ) 656235) ∧
    (10000*r^3/rowScale r ∈ Icc (123329:ℝ) 123330) := by
  obtain ⟨h₁,h₂⟩ := root_r_bound hr he
  have hlow : 0 < low := by norm_num [low]
  have hhi : 0 < high := by norm_num [high]
  have h₃ := pow_le_pow_left₀ hlow.le h₁ 2
  have h₄ := pow_le_pow_left₀ hr.le h₂ 2
  have ha := mul_le_mul h₁ (add_le_add_right h₃ 1) (by positivity) hr.le
  have hb := mul_le_mul h₂ (add_le_add_right h₄ 1) (by positivity) hhi.le
  have hp : 3.1415926 < π := by linarith [pi_gt_d20]
  have hq : π < 3.1415927 := by linarith [pi_lt_d20]
  unfold low high at *
  refine ⟨?_,by linarith,⟨by linarith,by linarith⟩,?_⟩
  · rw [rowScale,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hp.le (sq_nonneg r)]
  · rw [show 10000*r^3/rowScale r=20000*r*(1+r^2)/π by unfold rowScale; field_simp; ring]
    rw [mem_Icc,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
    constructor <;> linarith

def atanDifference (n d : IntPoly) (r C x : ℝ) :=
  intEval n x / intEval d x - (r*x-arctan (r*x))/C
def discDen (d : IntPoly) (k r x : ℝ) := k*(1+(r*x)^2)*(intEval d x)^2

lemma atan_derivative (n d : IntPoly) {k C r x : ℝ} (hk : 0 < k) (hc : 0 < C)
    (hd : 0 < intEval d x) :
    HasDerivAt (atanDifference n d r C)
      (disc n d k (k*r^2) (k*r^3/C) x/discDen d k r x) x := by
  have hv := (hasDerivAt_id' x).const_mul r
  have ht := (hasDerivAt_arctan (r*x)).comp x hv
  have h := ((intEval_derivative n x).div (intEval_derivative d x) hd.ne').sub
    ((hv.sub ht).div_const C)
  unfold atanDifference
  convert h using 1
  norm_num [disc,discDen,numerDiff]
  field_simp
  ring

lemma row_den_positive {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < intEval degreeOneDen x := by
  have h₀ := hx.1
  have h₁ := hx.2
  have hi : intEval degreeOneDen x =
      (1000+4280*x^2)*(1-x^2)*(37+3*x^2)+40*x^3*(4115+3060*x^2) := by
    norm_num [degreeOneDen,intEval]
    ring
  rw [hi]
  by_cases h : x = 1
  · norm_num [h]
  have hp : 0 < 1-x^2 := by nlinarith [lt_of_le_of_ne h₁ h]
  positivity

theorem degree_one_rational {r x : ℝ} (hr : 0 < r) (he : row r = 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    hOne r x ≤ intEval degreeOneNum x / intEval degreeOneDen x := by
  obtain ⟨hC,_,hb,hc⟩ := row_scale_bounds hr he
  have hp : 0 < rowScale r := by linarith
  apply sub_nonneg.mp
  apply nonneg_from_pattern (d:=atanDifference degreeOneNum degreeOneDen r (rowScale r))
    (w:=discDen degreeOneDen 100000 r) (disc_rectangle hb hc) _ _ _ _ hx
  · intro t ht
    have hd := row_den_positive ht
    unfold discDen
    positivity
  · intro t ht
    have h := atan_derivative degreeOneNum degreeOneDen (by norm_num : (0:ℝ) < 100000)
      hp (r:=r) (row_den_positive ht)
    rw [discOne, show 10*(10000*r^3/rowScale r)=100000*r^3/rowScale r by ring]
    exact h
  · norm_num [atanDifference,degreeOneNum,degreeOneDen,intEval]
  · have h : (r-arctan r)/rowScale r = 1 := by
      rw [← he]
      unfold rowScale row
      field_simp
    norm_num [atanDifference,degreeOneNum,degreeOneDen,intEval,h]

lemma scalar_row_cost {y g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t)
    (hy : y ≤ t*g/(g+t)) : y/(1-y/g) ≤ t := by
  have hs : 0 < g+t := by positivity
  have hlt : y < g := hy.trans_lt ((div_lt_iff₀ hs).mpr (by nlinarith))
  have hp : 0 < 1-y/g := sub_pos.mpr ((div_lt_one hg).mpr hlt)
  rw [div_le_iff₀ hp]
  rw [le_div_iff₀ hs] at hy
  field_simp
  linarith

theorem degree_one_cost {r x : ℝ} (hr : 0 < r) (he : row r = 1)
    (hx : x ∈ Ico (0:ℝ) 1) : hOne r x/(1-hOne r x/rowG x) ≤ costOne x := by
  have h₀ := hx.1
  have h₁ := hx.2
  have hp : 0 < 1-x^2 := by nlinarith
  have hg : 0 < rowG x := by unfold rowG; positivity
  have ht : 0 ≤ costOne x := by unfold costOne; positivity
  apply scalar_row_cost hg ht
  apply (degree_one_rational hr he ⟨h₀,h₁.le⟩).trans
  have hd := row_den_positive ⟨h₀,h₁.le⟩
  have hh : 0 < rowG x+costOne x := by positivity
  rw [div_le_div_iff₀ hd hh]
  norm_num [degreeOneNum,degreeOneDen,intEval,rowG,costOne]
  field_simp
  exact le_of_eq (by ring)

end
end Stability

