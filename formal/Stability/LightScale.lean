import Stability.Momentum

/-! Rescaling the convolution and comparison with the absolute odd kernel
in the original, unnormalized charge variables. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 1000000

def lightConvolution (B : ℝ) (y h z : Momentum) :=
  |⟪y,z⟫|/((B+‖z‖^2)^2*‖z-h‖^2)

lemma light_rescale {R : ℝ} (hr : 0 < R) {y : Momentum} (hy : 0 < ‖y‖)
    (h z : Momentum) :
    lightConvolution (R^2) y h (R • z) =
      (‖y‖/R^5)*lightProjection (‖y‖⁻¹ • y) (R⁻¹ • h) z := by
  have hh : R • z - h = R • (z-R⁻¹ • h) := by
    rw [smul_sub,smul_inv_smul₀ hr.ne']
  rw [lightConvolution,lightProjection,hh,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos (inv_pos.mpr hy),
    Real.norm_of_nonneg hr.le]
  rw [show R^2+(R*‖z‖)^2=R^2*(1+‖z‖^2) by ring]
  by_cases hzero : z-R⁻¹ • h = 0
  · simp [hzero]
  have hp := norm_pos_iff.mpr hzero
  field_simp

theorem light_scale_bound {R : ℝ} (hr : 0 < R) {y h : Momentum}
    (hh : ‖y‖^2+30*‖h‖^2 ≤ R^2) :
    Integrable (lightConvolution (R^2) y h) ∧
      R * (∫ z, lightConvolution (R^2) y h z) ≤ π*(126/125) := by
  by_cases hy : y = 0
  · have he : lightConvolution (R^2) 0 h = fun _ => 0 := by ext z; simp [lightConvolution]
    simp [hy,he,pi_pos.le]
  have hp := norm_pos_iff.mpr hy
  have hn : ‖‖y‖⁻¹ • y‖ = 1 := by simp [norm_smul,hp.ne']
  have hk : 30*‖R⁻¹ • h‖^2 ≤ 1-(‖y‖/R)^2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    field_simp
    linarith
  have hv := projection_integral hn (by positivity : 0 ≤ ‖y‖/R) hk
  have he : (fun z => lightConvolution (R^2) y h (R • z)) =
      fun z => (‖y‖/R^5)*lightProjection (‖y‖⁻¹ • y) (R⁻¹ • h) z :=
    funext (light_rescale hr hp h)
  have hi := Measure.integral_comp_smul volume (lightConvolution (R^2) y h) R
  rw [he,integral_const_mul,finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (by positivity),
      smul_eq_mul] at hi
  constructor
  · rw [← integrable_comp_smul_iff volume _ hr.ne',he]
    exact hv.1.const_mul _
  refine le_trans (le_of_eq ?_) hv.2
  field_simp at hi ⊢
  linarith

def lightOdd (b m : ℝ) (y z : Momentum) :=
  b*⟪y,z⟫/(π^2*((‖y‖^2+m+‖z‖^2)^2-4*b^2*⟪y,z⟫^2))

def invSquare (k : Momentum) := 1/‖k‖^2

lemma light_odd_symm (b m : ℝ) (y z : Momentum) : lightOdd b m y z = lightOdd b m z y := by
  unfold lightOdd
  rw [real_inner_comm y z,show ‖y‖^2+m+‖z‖^2 = ‖z‖^2+m+‖y‖^2 by ring]

lemma light_odd_dominate {b m : ℝ} (hb : 0 < b) (hb' : b < 1) (hm : 0 ≤ m)
    {y : Momentum} (hB : 0 < ‖y‖^2+m) (h z : Momentum) :
    |lightOdd b m y z| * invSquare (z-h) ≤
      (b/(π^2*(1-b^2)))*lightConvolution (‖y‖^2+m) y h z := by
  have hκ : 0 < 1-b^2 := by nlinarith
  have hb0 : 0 < ‖y‖^2+m+‖z‖^2 := by positivity
  have ha : 2*|⟪y,z⟫| ≤ ‖y‖^2+m+‖z‖^2 := by
    nlinarith [sq_nonneg (‖y‖-‖z‖),abs_real_inner_le_norm y z]
  have hs := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow,sq_abs] at hs
  have hd : (1-b^2)*(‖y‖^2+m+‖z‖^2)^2 ≤
      ((‖y‖^2+m+‖z‖^2)^2 - 4*b^2*⟪y,z⟫^2) := by
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg b)]
  have hp : 0 < (‖y‖^2+m+‖z‖^2)^2 - 4*b^2*⟪y,z⟫^2 :=
    lt_of_lt_of_le (by positivity) hd
  rw [lightOdd,abs_div,abs_mul,abs_of_pos hb,abs_of_pos (mul_pos (by positivity) hp)]
  have hv := div_le_div_of_nonneg_left (show 0 ≤ b*|⟪y,z⟫| by positivity)
    (show 0 < π^2*((1-b^2)*(‖y‖^2+m+‖z‖^2)^2) by positivity)
    (mul_le_mul_of_nonneg_left hd (sq_nonneg π))
  apply (mul_le_mul_of_nonneg_right hv (by unfold invSquare; positivity)).trans
  unfold lightConvolution invSquare
  simp only [div_eq_mul_inv,mul_inv_rev]
  exact le_of_eq (by ring)

end
end Stability

