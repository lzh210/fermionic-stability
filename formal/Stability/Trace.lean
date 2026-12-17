import Stability.ThirdRow

/-! Trace comparison without a summation oracle. The formulas for the
trace and the first two odd rows are the starting point. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 1000000

lemma atan_small {t : ℝ} (ht : 0 ≤ t) : arctan t ≤ t := by
  have h := poly_error 1 ht
  norm_num [poly] at h
  linarith

lemma atan_lower {t : ℝ} (ht : 0 ≤ t) : 3*t ≤ (t^2+3)*arctan t := by
  let f := fun s : ℝ => arctan s - 3*s/(s^2+3)
  have hd (s : ℝ) : HasDerivAt f (4*s^4/((1+s^2)*(s^2+3)^2)) s := by
    have hs := hasDerivAt_id' s
    have h := (hasDerivAt_arctan s).sub ((hs.const_mul 3).div
      ((hs.pow 2).add_const 3) (by dsimp; positivity))
    unfold f
    convert h using 1
    norm_num
    field_simp
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    (fun s => by rw [(hd s).deriv]; positivity)
  have hv : 3*t/(t^2+3) ≤ arctan t := by simpa [f] using hm ht
  rwa [mul_comm _ (arctan t), ← div_le_iff₀ (by positivity)]

lemma atan_trace_upper {t : ℝ} (ht : 0 ≤ t) :
    (t^2+3)*arctan t-3*t ≤ 4*t^5/15 := by
  let f := fun s : ℝ => (3*s+4*s^5/15)/(s^2+3)-arctan s
  have hd (s : ℝ) :
      HasDerivAt f (4*s^6*(6+s^2)/(5*(1+s^2)*(s^2+3)^2)) s := by
    have hs := hasDerivAt_id' s
    have h := (((hs.const_mul 3).add (((hs.pow 5).const_mul 4).div_const 15)).div
      ((hs.pow 2).add_const 3) (by dsimp; positivity)).sub (hasDerivAt_arctan s)
    unfold f
    convert h using 1
    norm_num
    field_simp
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    (fun s => by rw [(hd s).deriv]; positivity)
  have hv : arctan t ≤ (3*t+4*t^5/15)/(t^2+3) := by simpa [f] using hm ht
  rw [le_div_iff₀ (by positivity)] at hv
  linarith

lemma third_nonnegative {t : ℝ} (ht : 0 ≤ t) : 0 ≤ thirdExpr t := by
  let f := fun s : ℝ => s-arctan s-5*s^3/(9*s^2+15)
  have hd (s : ℝ) :
      HasDerivAt f (36*s^6/((1+s^2)*(9*s^2+15)^2)) s := by
    have hs := hasDerivAt_id' s
    have h := (hs.sub (hasDerivAt_arctan s)).sub (((hs.pow 3).const_mul 5).div
      (((hs.pow 2).const_mul 9).add_const 15) (by dsimp; positivity))
    unfold f
    convert h using 1
    norm_num
    field_simp
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    (fun s => by rw [(hd s).deriv]; positivity)
  have hv : 5*t^3/(9*t^2+15) ≤ t-arctan t := by simpa [f] using hm ht
  rw [div_le_iff₀ (by positivity)] at hv
  rcases ht.eq_or_lt with he|hp
  · norm_num [← he, thirdExpr]
  unfold thirdExpr
  field_simp
  linarith

lemma row_scale_pos {r : ℝ} (hr : 0 < r) : 0 < rowScale r := by
  unfold rowScale; positivity

lemma trace_estimates {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    0 ≤ hOne r x ∧ 3*hOne r x ≤ rowTrace r x ∧
    rowTrace r x ≤ r^3/rowScale r*x^3 ∧
    rowTrace r x-3*hOne r x ≤ 4*r^5/(15*rowScale r)*x^5 := by
  have hp := mul_nonneg hr.le hx
  have hc := row_scale_pos hr
  have h := atan_small hp
  have h₁ := atan_lower hp
  have h₂ := atan_trace_upper hp
  have h₃ := mul_le_mul_of_nonneg_left h (sq_nonneg x)
  unfold hOne rowTrace
  refine ⟨div_nonneg (sub_nonneg.mpr h) hc.le, ?_, ?_, ?_⟩
  all_goals field_simp; linarith

lemma three_factors {r x : ℝ} (hr : 0 < r) (he : row r = 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ hThree r x ∧ 0 < 1-hThree r x/rowG x ∧
    1/(1-hThree r x/rowG x) ≤ 1+costThree x/rowG x := by
  have hp := hx.1
  have hg : 0 < rowG x := by unfold rowG; positivity
  have ht : 0 ≤ costThree x := by unfold costThree; positivity
  have hd : 0 < rowG x+costThree x := by positivity
  have hn : 0 ≤ hThree r x :=
    div_nonneg (third_nonnegative (mul_nonneg hr.le hp)) (row_scale_pos hr).le
  have h := (le_div_iff₀ hd).mp (third_comparison hr he hx)
  have hlt : hThree r x < rowG x := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hh hd.le]
  have hb : 0 < 1-hThree r x/rowG x := sub_pos.mpr ((div_lt_one hg).mpr hlt)
  refine ⟨hn,hb,?_⟩
  rw [div_le_iff₀ hb]
  field_simp
  linarith

theorem high_trace_cost {r x : ℝ} (hr : 0 < r) (he : row r = 1)
    (hx : x ∈ Icc (0:ℝ) (1/4)) :
    (rowTrace r x-3*hOne r x)/(1-hThree r x/rowG x) ≤ 22*x^5 := by
  have hp := hx.1
  obtain ⟨hC,hr',_⟩ := row_scale_bounds hr he
  have hc := row_scale_pos hr
  have hv := (trace_estimates hr hp).2.2.2
  have hq := (three_factors hr he ⟨hp,by linarith [hx.2]⟩).2.2
  have hg : 37/40 ≤ rowG x := by unfold rowG; nlinarith
  have ht : costThree x ≤ 28/6400 := by
    unfold costThree; linarith [pow_le_pow_left₀ hp hx.2 3]
  have hy : 1/(1-hThree r x/rowG x) ≤ 101/100 := by
    apply hq.trans
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < rowG x)]
    linarith
  have hk : 4*r^5/(15*rowScale r) ≤ 108/5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ hr.le hr' 5]
  calc
    _ = (rowTrace r x-3*hOne r x)*(1/(1-hThree r x/rowG x)) := by ring
    _ ≤ (108/5*x^5)*(101/100) :=
      mul_le_mul (hv.trans (mul_le_mul_of_nonneg_right hk (by positivity))) hy
        (by have := (three_factors hr he ⟨hp,by linarith [hx.2]⟩).2.1; positivity)
        (by positivity)
    _ ≤ _ := by linarith [show 0 ≤ x^5 by positivity]

end
end Stability

