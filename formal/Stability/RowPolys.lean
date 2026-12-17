import Stability.Envelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Single-exchange polynomial derivative tests at the critical mass.
The integer coefficients are evaluated against the factored forms in
the row comparison theorems. -/
open Real Set
namespace Stability
local infixl:65 (name := RowPolys_polyPlus) " +ₚ " => polyPlus
local infixl:65 (name := RowPolys_polyDiff) " -ₚ " => polyDiff
local infixl:70 (name := RowPolys_polyTimes) " *ₚ " => polyTimes
local infixr:80 (name := RowPolys_polyPower) " ^ₚ " => polyPower

def degreeOneNum : IntPoly := [0,0,0,152255,0,125565,0,9180]
def degreeOneDen : IntPoly := [37000,0,124360,164600,-148520,122400,-12840]
def degreeThreeNum : IntPoly :=
  [0,0,0,6481385709750,0,2263379148261,1961932971600,140907680109]
def degreeThreeDen : IntPoly :=
  [1156250000000,0,4647416775000,350000000000,369216225000,1378407240000]

def numerDiff (n d : IntPoly) := polyD n *ₚ d -ₚ n *ₚ polyD d
def rowTest (n d : IntPoly) (a b c : ℤ) :=
  numerDiff n d *ₚ (polyConst a +ₚ polyScale b (polyVar ^ₚ 2)) -ₚ
  polyScale c (polyVar ^ₚ 2 *ₚ d ^ₚ 2)

def degreeOneTest (r j : ℤ) := rowTest degreeOneNum degreeOneDen 100000 r (10*j)
def degreeThreeTest := rowTest degreeThreeNum degreeThreeDen 1000000000
    (1000*2562^2) (2562^3)

def rowCheck (p : IntPoly) :=
  validCoeffs 0 5 2 p &&
  validCoeffs 4 10 5 (polyScale (-1) (polyD p)) &&
  validCoeffs 4 8 6 (polyScale (-1) p) &&
  validCoeffs 6 8 7 (polyScale (-1) p) &&
  validCoeffs 7 8 8 (polyScale (-1) p)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem row_corners :
    rowCheck (degreeOneTest 656234 123329) = true ∧
    rowCheck (degreeOneTest 656234 123330) = true ∧
    rowCheck (degreeOneTest 656235 123329) = true ∧
    rowCheck (degreeOneTest 656235 123330) = true := by decide +kernel

theorem row_three_signs :
    validCoeffs 0 2 1 degreeThreeTest = true ∧
    validCoeffs 1 2 2 degreeThreeTest = true := by decide +kernel

noncomputable section

def SignPattern (f : ℝ → ℝ) :=
    (∀ x ∈ Icc (0:ℝ) (2/5), 0 ≤ f x) ∧
    (∀ x ∈ Icc (1/2:ℝ) 1, f x ≤ 0) ∧
    AntitoneOn f (Icc (2/5:ℝ) (1/2))

lemma sign_pattern_poly (p : IntPoly) (hc : rowCheck p = true) : SignPattern (intEval p) := by
  simp only [rowCheck, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact poly_closed p 0 5 2 (by norm_num) (by norm_num) h₁
      (by norm_num; linarith [hx.1]) (by norm_num; linarith [hx.2])
  · intro x hx
    have hv : 0 ≤ intEval (polyScale (-1) p) x := by
      by_cases h : 8*x ≤ 6
      · exact poly_closed _ _ _ _ (by norm_num) (by norm_num) h₃
          (by norm_num; linarith [hx.1]) (by norm_num; linarith)
      by_cases h' : 8*x ≤ 7
      · exact poly_closed _ _ _ _ (by norm_num) (by norm_num) h₄
          (by norm_num; linarith) (by norm_num; linarith)
      exact poly_closed _ _ _ _ (by norm_num) (by norm_num) h₅
        (by norm_num; linarith) (by norm_num; linarith [hx.2])
    simpa using hv
  · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (intEval_continuous p).continuousOn (f' := intEval (polyD p))
      (fun x _ => (intEval_derivative p x).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hv := poly_closed _ 4 10 5 (by norm_num) (by norm_num) h₂ (s := x)
      (by norm_num; linarith [hx.1]) (by norm_num; linarith [hx.2])
    simpa using hv

theorem three_poly_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ intEval degreeThreeTest x := by
  by_cases h : 2*x ≤ 1
  · exact poly_closed _ _ _ _ (by norm_num) (by norm_num) row_three_signs.1
      (by norm_num; linarith [hx.1]) (by norm_num; linarith)
  exact poly_closed _ _ _ _ (by norm_num) (by norm_num) row_three_signs.2
    (by norm_num; linarith) (by norm_num; linarith [hx.2])

def disc (n d : IntPoly) (a b c x : ℝ) :=
  intEval (numerDiff n d) x * (a+b*x^2) - c*(x^2*(intEval d x)^2)

lemma disc_int (n d : IntPoly) (a b c : ℤ) :
    intEval (rowTest n d a b c) = disc n d a b c := by
  ext x
  simp only [disc,rowTest,intEval_diff,intEval_times,intEval_plus,
    intEval_const,intEval_scale,intEval_power,intEval_var]

def discOne (b c : ℝ) := disc degreeOneNum degreeOneDen 100000 b (10*c)

lemma disc_one_pattern {b c : ℤ} (h : rowCheck (degreeOneTest b c) = true) :
    SignPattern (discOne b c) := by
  have hh := sign_pattern_poly _ h
  rw [degreeOneTest,disc_int] at hh
  norm_num at hh
  exact hh

lemma affine_pattern {f g k : ℝ → ℝ} {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    (hf : SignPattern f) (hg : SignPattern g)
    (hk : ∀ x, k x = (1-w)*f x+w*g x) : SignPattern k := by
  have h₀ := hw.1
  have h₁ := sub_nonneg.mpr hw.2
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [hk]
    exact add_nonneg (mul_nonneg h₁ (hf.1 x hx)) (mul_nonneg h₀ (hg.1 x hx))
  · rw [hk]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁ (hf.2.1 x hx))
      (mul_nonpos_of_nonneg_of_nonpos h₀ (hg.2.1 x hx))
  · intro x hx y hy hxy
    rw [hk,hk]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2 hx hy hxy) h₁)
      (mul_le_mul_of_nonneg_left (hg.2.2 hx hy hxy) h₀)

theorem disc_rectangle {b c : ℝ} (hb : b ∈ Icc (656234:ℝ) 656235)
    (hc : c ∈ Icc (123329:ℝ) 123330) : SignPattern (discOne b c) := by
  have h₁ := disc_one_pattern row_corners.1
  have h₂ := disc_one_pattern row_corners.2.1
  have h₃ := disc_one_pattern row_corners.2.2.1
  have h₄ := disc_one_pattern row_corners.2.2.2
  norm_num at h₁ h₂ h₃ h₄
  have hw : c-123329 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hz : b-656234 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h₅ : SignPattern (discOne 656234 c) :=
    affine_pattern hw h₁ h₂ (by intro x; unfold discOne disc; ring)
  have h₆ : SignPattern (discOne 656235 c) :=
    affine_pattern hw h₃ h₄ (by intro x; unfold discOne disc; ring)
  exact affine_pattern hz h₅ h₆ (by intro x; unfold discOne disc; ring)

theorem nonneg_from_pattern {f d w : ℝ → ℝ} (h : SignPattern f)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt d (f x / w x) x)
    (h₀ : 0 ≤ d 0) (h₁ : 0 ≤ d 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ d x := by
  have cont : ContinuousOn d (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  by_cases hp : ∀ y ∈ Icc (0:ℝ) x, 0 ≤ f y
  · have sub : Icc (0:ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (cont.mono sub)
      (f' := fun t => f t/w t)
      (fun t ht => (hd t (sub (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => div_nonneg (hp t (interior_subset ht))
        (hw t (sub (interior_subset ht))).le)
    exact h₀.trans (hm (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1)
  push_neg at hp
  obtain ⟨y,hy,hneg⟩ := hp
  have hy' : 2/5 < y := by
    by_contra! hle
    exact hneg.not_ge (h.1 y ⟨hy.1,hle⟩)
  have sub : Icc x (1:ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left hx.1
  have hdec (t : ℝ) (ht : t ∈ Icc x 1) : f t ≤ 0 := by
    by_cases ht' : 1/2 ≤ t
    · exact h.2.1 t ⟨ht',ht.2⟩
    have hyt := hy.2.trans ht.1
    exact (h.2.2 ⟨hy'.le,by linarith⟩ ⟨hy'.le.trans hyt,by linarith⟩ hyt).trans hneg.le
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (cont.mono sub)
    (f' := fun t => f t/w t)
    (fun t ht => (hd t (sub (interior_subset ht))).hasDerivWithinAt)
    (fun t ht => div_nonpos_of_nonpos_of_nonneg (hdec t (interior_subset ht))
      (hw t (sub (interior_subset ht))).le)
  exact h₁.trans (hm (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2)

end
end Stability

