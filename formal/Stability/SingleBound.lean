import Stability.SingleExact

/-! Pointwise comparison of the exact row with the homogeneous one
and the resulting quadratic form bound on odd charges. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

@[fun_prop] lemma arctan_measurable : Measurable arctan := continuous_arctan.measurable

lemma arctan_contract {x t : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    x*arctan t ≤ arctan (t*x) := by
  let f := fun s => arctan (s*x) - x*arctan s
  have hv (s : ℝ) : HasDerivAt f (1/(1+(s*x)^2)*x-x*(1/(1+s^2))) s := by
    convert (((hasDerivAt_arctan (s*x)).comp s ((hasDerivAt_id' s).mul_const x)).sub
      ((hasDerivAt_arctan s).const_mul x)) using 1
    norm_num
  have hh : Monotone f := by
    apply monotone_of_deriv_nonneg (fun s => (hv s).differentiableAt)
    intro s
    rw [(hv s).deriv,sub_nonneg,mul_comm x]
    apply mul_le_mul_of_nonneg_right _ hx.1
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith [hx.1,hx.2])
      (sq_nonneg s)]
  simpa [f,sub_nonneg] using hh ht

lemma h_one_bounds {c x : ℝ} (hc : 0 < c) (hc' : c < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ hOne (tangent c) x ∧ hOne (tangent c) x ≤ x * angularNorm c := by
  have hh : 0 < 1-c^2 := by nlinarith
  have ht : 0 < tangent c := by unfold tangent; positivity
  have hp : arctan (tangent c*x) ≤ tangent c*x := by
    have h := poly_error 1 (mul_nonneg ht.le hx.1)
    norm_num [poly] at h
    linarith
  rw [hOne,row_scale_tangent hc hc',norm_closed hc hc']
  refine ⟨div_nonneg (sub_nonneg.mpr hp) (by positivity),?_⟩
  field_simp
  linarith [arctan_contract ht.le hx]

variable {c m : ℝ} {u : Vector3}

lemma single_x_range (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    (x : Momentum) : singleX c m x ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < 1-c^2 := by nlinarith
  have hD : 0 ≤ singleD c m x := Real.sqrt_nonneg _
  unfold singleX
  refine ⟨by positivity,?_⟩
  rcases hD.eq_or_lt with h|h
  · simp [← h]
  apply (div_le_one h).mpr
  rw [singleD,Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp.le]
  linarith

lemma single_price_range (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    (x : Momentum) :
    0 ≤ singlePrice c m x ∧ singlePrice c m x ≤ (√(1-c^2)*angularNorm c)*‖x‖ := by
  obtain ⟨hx,hy⟩ := h_one_bounds hc hc' (single_x_range hc hc' hm x)
  have hd : 0 ≤ singleD c m x := Real.sqrt_nonneg _
  refine ⟨mul_nonneg hd hx,(mul_le_mul_of_nonneg_left hy hd).trans ?_⟩
  by_cases h : x = 0
  · simp [h,singleX]
  have hp : 0 < 1-c^2 := by nlinarith
  have hD : 0 < singleD c m x := by unfold singleD; positivity
  rw [singleX]
  exact le_of_eq (by field_simp)

lemma single_price_radial (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) :
    RadialCost (singlePrice c m) := by
  constructor
  · intro R x
    simp only [singlePrice,singleX,singleD,R.norm_map]
  intro u hu
  apply (hu.2.const_mul (√(1-c^2)*angularNorm c)).mono'
  · have h := hu.1
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ (h.norm.pow_const 2)
    clear h hu u
    unfold singlePrice singleX singleD hOne
    fun_prop
  filter_upwards with x
  obtain ⟨hx,hy⟩ := single_price_range hc hc' hm x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ singlePrice c m x*‖u x‖^2),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)

theorem odd_price_bound (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain u)
    (ho : ∀ x, u (-x) = -u x) :
    singleValue c m u ≤ singleCost (singlePrice c m) u :=
  odd_single_schur hc hc' hm unit_row_weight (single_price_radial hc hc' hm)
    (momentum_ne_zero.mono fun _ hx => (dir_row_exact hc hc' hm hx).le) hu ho

theorem odd_scale_bound (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain u)
    (ho : ∀ x, u (-x) = -u x) :
    singleValue c m u ≤ angularNorm c * singleCost (fun x => √(1-c^2)*‖x‖) u := by
  apply (odd_price_bound hc hc' hm hu ho).trans
  unfold singleCost
  rw [← integral_const_mul]
  have hi : Integrable (fun x => √(1-c^2)*‖x‖ * ‖u x‖^2) := by
    simp_rw [mul_assoc]
    exact hu.2.const_mul _
  apply integral_mono ((single_price_radial hc hc' hm).finite hu) (hi.const_mul _)
  intro x
  linarith [mul_le_mul_of_nonneg_right (single_price_range hc hc' hm x).2 (sq_nonneg ‖u x‖)]

end
end Stability
