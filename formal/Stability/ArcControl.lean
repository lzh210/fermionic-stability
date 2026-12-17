import Stability.ArcPolynomial

/-! A uniform, relative approximation to arctan after a bounded
change of variable. Neither interpolation data nor rounded coefficients
enter the proof. -/
open Real Set Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

def arcCosine (x : ℝ) := (√(1+x^2))⁻¹
def arcPrimitive (x : ℝ) := x * arcCosine x * arcPoly (arcCosine x)
def arcError (x : ℝ) := arcPrimitive x - arctan x

lemma arc_cos_range (x : ℝ) : arcCosine x ∈ Ioc (0:ℝ) 1 := by
  unfold arcCosine
  exact ⟨by positivity,inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith))⟩

lemma arc_cos_square (x : ℝ) : arcCosine x ^2 = 1/(1+x^2) := by
  rw [arcCosine,inv_pow,sq_sqrt (by positivity),one_div]

lemma arc_cos_identity (x : ℝ) : x^2 * arcCosine x^2 = 1-arcCosine x^2 := by
  rw [arc_cos_square]
  field_simp
  ring

lemma arc_cos_deriv (x : ℝ) : HasDerivAt arcCosine (-x*arcCosine x^3) x := by
  have h := (((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity)).inv (by positivity)
  unfold arcCosine
  convert h using 1
  norm_num
  field_simp

lemma arc_primitive_deriv (x : ℝ) :
    HasDerivAt arcPrimitive (arcCosine x^2*(1+arcEps*arcT (2*arcCosine x-1))) x := by
  have h := ((hasDerivAt_id' x).mul (arc_cos_deriv x)).mul
    ((arc_poly_deriv (arcCosine x)).comp x (arc_cos_deriv x))
  rw [← arc_poly_residual]
  unfold arcPrimitive
  convert h using 1
  simp only [Function.comp_apply,Pi.mul_apply]
  linear_combination (arcCosine x*arcPoly (arcCosine x) -
    arcCosine x^2 * arcGrad (arcCosine x)) * arc_cos_identity x

lemma arc_error_deriv (x : ℝ) :
    HasDerivAt arcError (arcEps*arcT (2*arcCosine x-1)*arcCosine x^2) x := by
  convert (arc_primitive_deriv x).sub (hasDerivAt_arctan x) using 1
  rw [← arc_cos_square]
  ring

lemma arc_error_bound {x : ℝ} (hx : 0 ≤ x) : |arcError x| ≤ arcEps*arctan x := by
  have h (a : ℝ) (ha : |a| ≤ 1) : 0 ≤ arcEps*arctan x + a*arcError x := by
    let g := fun z => arcEps*arctan z + a*arcError z
    have hd (z : ℝ) : HasDerivAt g
        (arcEps*(1+a*arcT (2*arcCosine z-1))*arcCosine z^2) z := by
      convert ((hasDerivAt_arctan z).const_mul arcEps).add
        ((arc_error_deriv z).const_mul a) using 1
      rw [← arc_cos_square]
      ring
    have hm : Monotone g := by
      apply monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
      intro z
      obtain ⟨h₁,h₂⟩ := arc_cos_range z
      have hb := mul_le_mul ha (arc_t_bound h₁.le h₂) (abs_nonneg _) zero_le_one
      rw [← abs_mul,abs_le] at hb
      rw [(hd z).deriv]
      exact mul_nonneg (mul_nonneg (by unfold arcEps; positivity) (by linarith)) (sq_nonneg _)
    simpa [g,arcError,arcPrimitive] using hm hx
  rw [abs_le]
  constructor <;> linarith only [h 1 (by norm_num),h (-1) (by norm_num)]

lemma arc_w_cos (x : ℝ) (hx : 0 < x) :
    x * arcCosine x * arcW (arcCosine x) = arctan x := by
  have hp := (arc_cos_range x).1
  rw [arcW,arc_cos_square,one_div_div,div_one,add_sub_cancel_left,atanF,
    if_neg (by positivity),Real.sqrt_sq hx.le]
  field_simp

theorem arc_w_poly {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    |arcW u - arcPoly u| ≤ 2*arcEps := by
  obtain ⟨h₁,h₂⟩ := hu
  rcases h₂.eq_or_lt with he|he
  · rw [he,arc_w_one]
    exact arc_poly_end.trans (by unfold arcEps; norm_num)
  let x := √(1/u^2-1)
  have hx : 0 < x := Real.sqrt_pos.mpr (arc_arg h₁ he)
  have hv : arcCosine x = u := by
    rw [arcCosine,show x^2 = 1/u^2-1 from sq_sqrt (arc_arg h₁ he).le,
      add_sub_cancel,one_div,Real.sqrt_inv,Real.sqrt_sq h₁.le,inv_inv]
  have h := arc_error_bound hx.le
  rw [arcError,arcPrimitive,← arc_w_cos x hx,hv,← mul_sub,abs_mul,
    abs_of_pos (mul_pos hx h₁),mul_left_comm arcEps] at h
  have hi := le_of_mul_le_mul_left h (mul_pos hx h₁)
  rw [abs_sub_comm] at hi
  rw [mul_comm 2]
  exact hi.trans (mul_le_mul_of_nonneg_left (arc_w_bounds ⟨h₁,he.le⟩).2
    (by unfold arcEps; positivity))

end
end Stability
