import Stability.ChannelPrice

/-! A polynomial upper bound for the inverse heavy gap. Its error
vanishes to the required order at the critical endpoint. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 910000

def gapPolynomial : IntPoly :=
  [30525,0,5059672,-16460000,21570602,-12240000,2036400,0,26001]

lemma gap_polynomial_positive {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ intEval gapPolynomial x :=
  poly_closed _ 0 1 1 (by norm_num) (by norm_num) (by decide)
    (by norm_num; exact hx.1) (by norm_num; exact hx.2)

def inverseRow (x : ℝ) := (109+27*x^2)/100

theorem inverse_row_bound {r x : ℝ} (hr : 0 < r) (he : row r = 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    1-x^2 ≤ (rowG x-hOne r x)*inverseRow x := by
  have hd := row_den_positive hx
  have hn : 0 ≤ inverseRow x := by unfold inverseRow; positivity
  have hp : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have h := mul_nonneg hp (gap_polynomial_positive hx)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (degree_one_rational hr he hx) _) hn)
  rw [sub_div' hd.ne',div_mul_eq_mul_div,le_div_iff₀ hd]
  norm_num only [gapPolynomial,degreeOneNum,degreeOneDen,intEval,rowG,inverseRow,
    Int.cast_ofNat,Int.cast_neg,Int.cast_zero] at h ⊢
  linarith only [h]

def heavyInverse (b : ℝ) (p : Pair3) :=
  34/25 * (homD b p/(heavyD b*‖p.2‖^2)) - 27/100 / homD b p

variable {r b : ℝ} {p : Pair3}

lemma heavy_inverse_factor (hb : 0 < b) (ha : b < 1)
    (hp : 0 < homD b p) (hx : heavyFraction b p ∈ Ico (0:ℝ) 1) :
    heavyInverse b p = inverseRow (heavyFraction b p) /
      (homD b p*(1-heavyFraction b p^2)) := by
  have ht : 0 < 1-heavyFraction b p^2 := by nlinarith [hx.1,hx.2]
  have hg : heavyD b*‖p.2‖^2 = homD b p*(1-heavyFraction b p^2)*homD b p :=
    (div_eq_iff hp.ne').mp (debit_square hb ha hp)
  rw [heavyInverse,hg,inverseRow]
  field_simp
  ring

theorem critical_inverse (hr : 0 < r) (he : row r = 1) :
    ∀ᵐ p, 0 < heavyGap (lightMass r) p ∧
      (heavyGap (lightMass r) p)⁻¹ ≤ heavyInverse (lightMass r) p := by
  have hb := critical_light hr he
  have ha := (light_parameters hb).1
  filter_upwards [heavy_fraction_range hb.1 ha] with p hx
  obtain ⟨hp,hx⟩ := hx
  have h := inverse_row_bound hr he (Ico_subset_Icc_self hx)
  let x := heavyFraction (lightMass r) p
  have ht : 0 < 1-x^2 := by unfold x; nlinarith [hx.1,hx.2]
  have hn : 0 < inverseRow x := by unfold inverseRow; positivity
  have hy : 0 < rowG x-hOne r x := pos_of_mul_pos_left (ht.trans_le h) hn.le
  rw [gap_factor hb.1 ha hp,critical_tangent hr he,heavy_inverse_factor hb.1 ha hp hx]
  refine ⟨mul_pos hp hy,?_⟩
  change (homD (lightMass r) p*(rowG x-hOne r x))⁻¹ ≤ inverseRow x/(homD (lightMass r) p*(1-x^2))
  rw [← one_div]
  field_simp
  linarith only [h]

end
end Stability
