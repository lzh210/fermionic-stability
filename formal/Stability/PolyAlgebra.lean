import Stability.Polynomial

/-! Integer polynomial arithmetic, with evaluation and derivative theorems. -/

namespace Stability

abbrev IntPoly := List ℤ

def polyPlus : IntPoly → IntPoly → IntPoly
  | [], q => q
  | p, [] => p
  | c::cs, d::ds => (c+d)::polyPlus cs ds

def polyScale (a : ℤ) : IntPoly → IntPoly
  | [] => []
  | c::cs => a*c::polyScale a cs

def polyDiff (p q : IntPoly) := polyPlus p (polyScale (-1) q)

def polyTimes : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | c::cs, q => polyPlus (polyScale c q) (0::polyTimes cs q)

def polyPower (p : IntPoly) : ℕ → IntPoly
  | 0 => [1]
  | n+1 => polyTimes p (polyPower p n)

def polyD : IntPoly → IntPoly
  | [] => []
  | _::cs => polyPlus cs (0::polyD cs)

def polyVar : IntPoly := [0, 1]
def polyConst (n : ℤ) : IntPoly := [n]

noncomputable section

@[simp] lemma intEval_plus (p q : IntPoly) (x : ℝ) :
    intEval (polyPlus p q) x = intEval p x + intEval q x := by
  induction p generalizing q with
  | nil => simp [polyPlus, intEval]
  | cons c cs ih =>
    cases q with
    | nil => simp [polyPlus, intEval]
    | cons d ds =>
      simp only [polyPlus, intEval, ih, Int.cast_add]
      ring

@[simp] lemma intEval_scale (a : ℤ) (p : IntPoly) (x : ℝ) :
    intEval (polyScale a p) x = a * intEval p x := by
  induction p with
  | nil => simp [polyScale, intEval]
  | cons c cs ih =>
    simp only [polyScale, intEval, ih, Int.cast_mul]
    ring

@[simp] lemma intEval_diff (p q : IntPoly) (x : ℝ) :
    intEval (polyDiff p q) x = intEval p x - intEval q x := by
  simp [polyDiff, sub_eq_add_neg]

@[simp] lemma intEval_times (p q : IntPoly) (x : ℝ) :
    intEval (polyTimes p q) x = intEval p x * intEval q x := by
  induction p with
  | nil => simp [polyTimes, intEval]
  | cons c cs ih =>
    simp only [polyTimes, intEval_plus, intEval_scale, intEval, ih, Int.cast_zero]
    ring

@[simp] lemma intEval_power (p : IntPoly) (n : ℕ) (x : ℝ) :
    intEval (polyPower p n) x = (intEval p x)^n := by
  induction n with
  | zero => simp [polyPower, intEval]
  | succ n ih => simp [polyPower, ih, pow_succ']

@[simp] lemma intEval_var (x : ℝ) : intEval polyVar x = x := by
  simp [polyVar, intEval]

@[simp] lemma intEval_const (c : ℤ) (x : ℝ) : intEval (polyConst c) x = c := by
  simp [polyConst, intEval]

lemma intEval_derivative (p : IntPoly) (x : ℝ) :
    HasDerivAt (intEval p) (intEval (polyD p) x) x := by
  induction p with
  | nil => simpa [intEval, polyD] using (hasDerivAt_const x (0:ℝ))
  | cons c cs ih =>
    have h := ((hasDerivAt_id' x).mul ih).const_add (c : ℝ)
    rw [polyD, intEval_plus, intEval]
    simpa only [Int.cast_zero, one_mul, zero_add, intEval, id_eq] using h

lemma intEval_continuous (p : IntPoly) : Continuous (intEval p) :=
  continuous_iff_continuousAt.mpr fun x => (intEval_derivative p x).continuousAt

def validTwo (p : IntPoly) := validCoeffs 0 5 4 p && validCoeffs 4 5 5 p

theorem intEval_nonneg (p : IntPoly) (hc : validTwo p = true)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : 0 ≤ intEval p x := by
  simp only [validTwo, Bool.and_eq_true] at hc
  by_cases h : 5*x < 4
  · apply poly_on_segment p 0 5 4 (by norm_num) hc.1
    · norm_num; linarith
    · norm_num; linarith
  · apply poly_on_segment p 4 5 5 (by norm_num) hc.2
    · norm_num; linarith
    · norm_num; linarith

end
end Stability
