import Mathlib.Tactic

/-! Kinematic identities, per Cartesian component, and mode gap estimates. -/
namespace Stability

theorem pair_diagonal (a p k : ℝ) :
    (1-a)*p^2 + a*k^2 + a*(1-a)*(p+k)^2 =
    ((1-a)*p-a*k)^2 + 2*a*(1-a)*(p+k)^2 := by ring

theorem exchange_diagonal (a p k : ℝ) (ha : 0 < a) :
    (1-a)*p^2 + a*k^2 + a*(1-a)*(p+k)^2 =
    (1-a^2)*(p + a/(1+a)*k)^2 + 2*a/(1+a)*k^2 := by
  field_simp
  ring

theorem exchange_denominator (a p q k : ℝ) (ha : 0 < a) :
    let x := p + a/(1+a)*k
    let y := q + a/(1+a)*k
    (1-a)*(p^2+q^2) + a*(k^2+(p+q+k)^2) =
    x^2+y^2+2*a*x*y+2*a/(1+a)*k^2 := by
  dsimp
  field_simp
  ring

theorem double_rotation (c s X Y : ℝ) (hs : c^2+s^2=1) :
    (c*X+s*Y)^2 + (s*X-c*Y)^2=X^2+Y^2 := by
  linear_combination (X^2+Y^2)*hs

theorem mode_gap {X Y h : ℝ} (hu : X^2+Y^2=1) (hh : h ≤ X) :
    3/8*Y^2 ≤ 1-1/8*Y^2-h := by
  nlinarith [sq_nonneg (1-X)]

theorem angular_separation {X Y u c s : ℝ}
    (hu : X^2+Y^2=1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : 9/10 ≤ c) (hs : s ≤ 1)
    (h : c*X-s*Y ≤ u) (hp : 0 ≤ u) :
    1/4 ≤ Y^2 + u := by
  by_cases hY : 1/2 ≤ Y
  · nlinarith
  have hX : 5/6 ≤ X := by nlinarith
  nlinarith

/-- The measure factor and elementary logarithmic-frequency argument used
in the pointwise Gram estimate. -/
theorem gram_term_sign {t : ℝ} (ht : 0 < t) :
    32*t/(9 + 16*t^2) < 3*t/(1+t^2)+(4/3)*t/(1+2/3*t^2) := by
  field_simp
  nlinarith [sq_nonneg t, show 0 ≤ t^4 by positivity]

/-- Upper bound on the heavy correction at a small shift ratio. -/
theorem heavy_tail {X Y h G : ℝ} (hX : 0 ≤ X) (hY : 0 < Y)
    (hu : X^2+Y^2=1) (h0 : 0 ≤ h) (hh : h ≤ X)
    (hG : G = 1 - 1/8*Y^2) :
    (X*Y)^3 * (h*G/(G-h)) ≤ 8/3*Y := by
  have hgap : 3/8*Y^2 ≤ G-h := hG.symm ▸ mode_gap hu hh
  have hx : X ≤ 1 := by nlinarith [sq_nonneg Y]
  have hden : 0 < G-h := lt_of_lt_of_le (by positivity) hgap
  have hgle : G ≤ 1 := by nlinarith
  have hhg : h*G ≤ 1 := mul_le_one₀ (hh.trans hx) (by linarith) hgle
  rw [← mul_div_assoc, div_le_iff₀ hden]
  have hx3 : (X*Y)^3 ≤ Y^3 := by gcongr; nlinarith
  have hp : 0 ≤ h*G := mul_nonneg h0 (by linarith)
  have h1 := mul_le_mul hx3 hhg hp (pow_nonneg hY.le 3)
  nlinarith [mul_le_mul_of_nonneg_left hgap hY.le]

end Stability
