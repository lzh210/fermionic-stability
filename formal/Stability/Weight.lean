import Mathlib.Tactic

/-!
Algebra of the positive Schur weight on the log line. The two directions
of the convolution displacement have multiplicative ratios (1+r)/(1-r)
and its reciprocal. In the manuscript r = tanh(t/2).
-/
namespace Stability
noncomputable section

def weight (x : ℝ) := (2+x)/(2*(1+x))

def slope (x : ℝ) :=
  if x ≤ 1 then x*(1-x)/((1+x/2)*(1+x)^2) else (1-x)/(2*(2+x))

def signedBound (x : ℝ) :=
  if x ≤ 1 then 3/40 * (x*(1-x)/((1+x/2)*(1+x)^2))
  else -(7/50) * ((x-1)/(2+x))

theorem weight_pos {x : ℝ} (hx : 0 ≤ x) : 0 < weight x := by
  unfold weight; positivity

theorem weight_antitone {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    weight y ≤ weight x := by
  have : 0 ≤ y := hx.trans h
  unfold weight
  field_simp
  linarith

theorem weight_pair {x r : ℝ} (hx : 0 < x) (hra : -1 < r) (hrb : r < 1) :
    1 - (weight (x*((1+r)/(1-r))) + weight (x*((1-r)/(1+r)))) / (2*weight x)
    = x*(1-x)/(2+x) * (2*r^2/((1+x)^2-(1-x)^2*r^2)) := by
  have h₁ : 0 < 1-r := by linarith
  have h₂ : 0 < 1+r := by linarith
  have h₃ : 0 < (1+x)^2-(1-x)^2*r^2 := by
    nlinarith [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 1-r^2 by nlinarith)]
  rw [← mul_div_assoc _ (2*r^2) _, eq_div_iff h₃.ne']
  unfold weight
  field_simp
  ring

theorem weight_pair_lower {x r : ℝ} (hx : 0 < x) (hra : -1 < r) (hrb : r < 1) :
    slope x * r^2 ≤
    1 - (weight (x*((1+r)/(1-r))) + weight (x*((1-r)/(1+r)))) / (2*weight x) := by
  rw [weight_pair hx hra hrb]
  have hd : 4*x ≤ (1+x)^2-(1-x)^2*r^2 := by
    nlinarith [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 1-r^2 by nlinarith)]
  have h₃ : 0 < (1+x)^2-(1-x)^2*r^2 := by linarith
  unfold slope
  split
  next h =>
    have h₁ : 0 ≤ x*(1-x)/(2+x) := by
      have hp : 0 ≤ 1-x := by linarith
      positivity
    have h₂ : (1+x)^2-(1-x)^2*r^2 ≤ (1+x)^2 := sub_le_self _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (show 0 ≤ 2*r^2 by positivity) h₃ h₂) h₁)
    exact le_of_eq (by field_simp)
  next h =>
    have h₁ : x*(1-x)/(2+x) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith)
    apply le_trans _ (mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left (show 0 ≤ 2*r^2 by positivity) (by positivity) hd) h₁)
    exact le_of_eq (by field_simp; ring)

theorem moment_lower {x Q : ℝ} (hx : 0 < x) (hl : 3/40 ≤ Q) (hu : Q ≤ 7/25) :
    signedBound x ≤ slope x * Q := by
  unfold signedBound slope
  split
  next h =>
    rw [mul_comm _ Q]
    have h₁ : 0 ≤ 1-x := by linarith
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  next h =>
    have h₁ : (1-x)/(2*(2+x)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    apply le_trans _ (mul_le_mul_of_nonpos_left hu h₁)
    exact le_of_eq (by field_simp; ring)

theorem weight_ratio {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hz' : z ≤ 1) :
    4/5*(1-z) ≤ 1 - z * weight x / weight (x/z) := by
  have hratio : 1 - z * weight x / weight (x/z) =
      (1-z)*(1 - x*z/((1+x)*(2*z+x))) := by
    unfold weight
    field_simp
    ring
  rw [hratio, mul_comm (4/5:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have h₁ : x*z/((1+x)*(2*z+x)) ≤ 1/5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith) (sq_nonneg x),
      mul_nonneg hz.le (sq_nonneg (1-x))]
  linarith

theorem signed_range {x : ℝ} (hx : 0 < x) :
    -(7/50) ≤ signedBound x ∧ signedBound x ≤ 1/50 := by
  unfold signedBound
  split
  next h =>
    have h₁ : 0 ≤ 1-x := by linarith
    have h₂ : 1 ≤ (1+x/2)*(1+x)^2 := by nlinarith [pow_pos hx 3]
    constructor
    · exact le_trans (by norm_num : -(7/50:ℝ) ≤ 0) (by positivity)
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x-1/2)]
  next h =>
    have h₁ : 0 ≤ (x-1)/(2+x) := div_nonneg (by linarith) (by positivity)
    have h₂ : (x-1)/(2+x) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    constructor <;> linarith

theorem signed_multiplier {x z d : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hz' : z ≤ 1) (hd : signedBound x ≤ d) :
    signedBound x + 3/4*(1-z) ≤ 1 - z * weight x / weight (x/z) * (1-d) := by
  have hratio := weight_ratio hx hz hz'
  have h₀ : 0 ≤ z * weight x / weight (x/z) :=
    div_nonneg (mul_nonneg hz.le (weight_pos hx.le).le) (weight_pos (by positivity)).le
  have h₁ := (signed_range hx).2
  have h₂ := mul_le_mul_of_nonneg_left hd h₀
  have h₃ := mul_le_mul_of_nonneg_left
    (show 15/16 ≤ 1-signedBound x by linarith) (show 0 ≤ 4/5*(1-z) by linarith)
  have h₄ := mul_le_mul_of_nonneg_right hratio (show 0 ≤ 1-signedBound x by linarith)
  linarith

end
end Stability
