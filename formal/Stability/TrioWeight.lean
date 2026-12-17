import Stability.Weight

/-! A uniform signed deficit for the trimer at spectral scale 9/4.
The two polynomial identities below are certificates on half-lines. -/
open Real
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

lemma trio_signed_small {x : ℝ} (hx : 0 < x) (hy : x ≤ 1) :
    0 ≤ 1+(4*x/9)^2 - (1 + x/18 - signedBound x)^2 := by
  have he : 1+(4*x/9)^2 - (1 + x/18 - signedBound x)^2 =
      x * ((11*x-3)^2*(53+175*x+220*x^2+114*x^3) +
        83 + 2*x + 19*x^2 + 38*x^3 + 44*x^4 + 1146*x^5 + 5200*x^6 + 700*x^7) /
          (3600*(1+x)^4*(2+x)^2) := by
    rw [signedBound,if_pos hy]
    field_simp
    ring
  rw [he]
  positivity

lemma trio_signed_large {x : ℝ} (hx : 1 < x) :
    0 ≤ 1+(4*x/9)^2 - (1 + x/18 - signedBound x)^2 := by
  have hp : 0 < x := by linarith
  have hq : 0 < x-1 := by linarith
  have he : 1+(4*x/9)^2 - (1 + x/18 - signedBound x)^2 =
      (4375*(x-1)^4 + 32150*(x-1)^3 + 70609*(x-1)^2 + 47550*(x-1) + 16875) /
        (22500*(2+x)^2) := by
    rw [signedBound,if_neg hx.not_ge]
    field_simp
    ring
  rw [he]
  positivity

theorem trio_signed_scalar {x : ℝ} (hx : 0 < x) :
    x/18 ≤ √(1+(4*x/9)^2) - (1-signedBound x) := by
  have hl : 0 ≤ 1+x/18-signedBound x := by linarith only [hx,(signed_range hx).2]
  have h : 1+x/18-signedBound x ≤ √(1+(4*x/9)^2) := by
    rw [Real.le_sqrt hl (by positivity),← sub_nonneg]
    rcases le_or_gt x 1 with h|h
    · exact trio_signed_small hx h
    exact trio_signed_large h
  linarith only [h]

theorem trio_shift_scalar {D σ : ℝ} (hd : 0 < D) (hs : 0 < σ) :
    √σ/8 ≤ √(D^2+σ) - D*(1-signedBound (9/4*√σ/D)) := by
  let x := 9/4*√σ/D
  have hx : 0 < x := by unfold x; positivity
  have he : D*√(1+(4*x/9)^2) = √(D^2+σ) := by
    conv_lhs => lhs; rw [← Real.sqrt_sq hd.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    unfold x
    field_simp
    rw [Real.sq_sqrt hs.le]
  have h := mul_le_mul_of_nonneg_left (trio_signed_scalar hx) hd.le
  rw [mul_sub,he,show D*(x/18) = √σ/8 by unfold x; field_simp; norm_num] at h
  exact h

end
end Stability

