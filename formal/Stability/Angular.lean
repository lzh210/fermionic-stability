import Stability.Critical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Evaluation of the degree-one Schur integral and its comparison with the
homogeneous trimer norm. Variables are real and z is the rescaled cosine.
-/
open Set Real MeasureTheory
namespace Stability
noncomputable section

def primitive (z : ℝ) := z - √(1-z^2)*arcsin z

def angular (z : ℝ) := z * arcsin z / √(1-z^2)

lemma primitive_hasDeriv {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt primitive (angular z) z := by
  have hp : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  have hs := Real.sqrt_pos_of_pos hp
  have hi := hasDerivAt_id' z
  have hd := hi.sub ((((hi.pow 2).const_sub 1).sqrt hp.ne').mul
    (Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne))
  unfold primitive angular
  convert hd using 1
  norm_num
  field_simp
  ring

theorem degree_one_integral {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    (∫ z in (0:ℝ)..c, angular z) = c - √(1-c^2)*arcsin c := by
  have hz : ∀ z ∈ uIcc 0 c, z ∈ Ioo (-1:ℝ) 1 := by
    rw [uIcc_of_le hc.le]
    exact fun z h => ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 hc'⟩
  have cont : ContinuousOn angular (uIcc 0 c) := by
    unfold angular
    apply ContinuousOn.div (continuousOn_id.mul Real.continuous_arcsin.continuousOn)
      (by fun_prop)
    intro z h
    exact (Real.sqrt_pos_of_pos (by nlinarith [(hz z h).1,(hz z h).2] : 0 < 1-z^2)).ne'
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z h => primitive_hasDeriv (hz z h)) (cont.intervalIntegrable)
  simpa [primitive] using hv

def angularNorm (c : ℝ) : ℝ :=
  2 / (π*c^2*√(1-c^2)) * ∫ z in (0:ℝ)..c, angular z

def tangent (c : ℝ) := c / √(1-c^2)

/-- This equality links the integral to the function whose critical root was
bracketed independently using rational Taylor polynomials. -/
theorem norm_eq_row {c : ℝ} (h : 0 < c) (h' : c < 1) :
    angularNorm c = row (tangent c) := by
  have hs : 0 < 1-c^2 := by nlinarith
  have hsq := Real.sq_sqrt hs.le
  have hsqrt := Real.sqrt_pos_of_pos hs
  have hu : 1 + tangent c ^ 2 = 1/(1-c^2) := by
    rw [tangent, div_pow, hsq]
    field_simp
    ring
  unfold angularNorm row
  rw [degree_one_integral h h', arcsin_eq_arctan (show c ∈ Ioo (-(1:ℝ)) 1 from
    ⟨by linarith, h'⟩), hu]
  unfold tangent
  field_simp
  ring_nf
  rw [hsq]
  linear_combination (√(1-c^2) * arctan (c * (√(1-c^2))⁻¹)) * hsq

theorem ratio_tangent {c : ℝ} (h : 0 < c) (h' : c < 1) :
    ratio (tangent c) = c / (1-c) := by
  have hs : 0 < 1-c^2 := by nlinarith
  have ht : 0 < tangent c := by unfold tangent; positivity
  have hsq := Real.sq_sqrt hs.le
  have hu : 1 + tangent c ^ 2 = 1/(1-c^2) := by
    rw [tangent, div_pow, hsq]
    field_simp
    ring
  have hU : tangent c / √(1+tangent c^2) = c := by
    rw [hu, Real.sqrt_div (by norm_num), Real.sqrt_one, tangent]
    have hh := Real.sqrt_pos_of_pos hs
    field_simp
  rw [← ratio_identity ht]
  exact congrArg (fun x : ℝ => x / (1-x)) hU

theorem angular_threshold {r c : ℝ} (hr : 0 < r) (he : row r = 1)
    (h : 0 < c) (h' : c < 1) :
    angularNorm c ≤ 1 ↔ c/(1-c) ≤ ratio r := by
  have ht : 0 < tangent c := by
    have : 0 < 1-c^2 := by nlinarith
    unfold tangent; positivity
  rw [norm_eq_row h h', ← ratio_tangent h h', ← he,
    row_strict.le_iff_le ht hr, ratio_strict.le_iff_le ht hr]

end
end Stability

