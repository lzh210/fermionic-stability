import Mathlib.Tactic

/-!
Proof by positive polynomial coefficients after a fractional linear change.
Everything in the check is computed using lists of integer pairs. A true
Boolean suffices for a mathematical inequality on an entire real interval.
-/

namespace Stability

def intEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => (c : ℝ) + x * intEval cs x

abbrev CoefPair := ℤ × ℤ

def leftCoef (a b c : ℤ) (p : CoefPair) : CoefPair :=
  (a * p.1 + c * p.2, b * p.2)

/-- Form (a+d*t)*P+c*(1+t)*D and b*(1+t)*D, with carry k. -/
def coefStep (a b d c : ℤ) : CoefPair → List CoefPair → List CoefPair
  | k, [] => [k]
  | k, p::ps => (k + leftCoef a b c p)::coefStep a b d c (leftCoef d b c p) ps

def homCoeffs (a b d : ℤ) : List ℤ → List CoefPair
  | [] => [(0, 1)]
  | c::cs => coefStep a b d c (0, 0) (homCoeffs a b d cs)

def validCoeffs (a b d : ℤ) (cs : List ℤ) : Bool :=
  (homCoeffs a b d cs).all (fun p => decide (0 ≤ p.1))

noncomputable section
def numEval : List CoefPair → ℝ → ℝ
  | [], _ => 0
  | p::ps, t => (p.1 : ℝ) + t * numEval ps t

def denEval : List CoefPair → ℝ → ℝ
  | [], _ => 0
  | p::ps, t => (p.2 : ℝ) + t * denEval ps t

lemma coefStep_num (a b d c : ℤ) (k : CoefPair) (cs : List CoefPair) (t : ℝ) :
    numEval (coefStep a b d c k cs) t =
      k.1 + (a+d*t)*numEval cs t + c*(1+t)*denEval cs t := by
  induction cs generalizing k with
  | nil => simp [coefStep, numEval, denEval]
  | cons p ps ih =>
    rw [coefStep, numEval, ih, numEval, denEval]
    simp only [Prod.fst_add, leftCoef, Int.cast_add, Int.cast_mul]
    ring

lemma coefStep_den (a b d c : ℤ) (k : CoefPair) (cs : List CoefPair) (t : ℝ) :
    denEval (coefStep a b d c k cs) t =
      k.2 + b*(1+t)*denEval cs t := by
  induction cs generalizing k with
  | nil => simp [coefStep, denEval]
  | cons p ps ih =>
    rw [coefStep, denEval, ih, denEval]
    simp only [Prod.snd_add, leftCoef, Int.cast_add, Int.cast_mul]
    ring

lemma homCoeffs_den (a b d : ℤ) (cs : List ℤ) (t : ℝ) :
    denEval (homCoeffs a b d cs) t = ((b:ℝ)*(1+t))^cs.length := by
  induction cs with
  | nil => simp [homCoeffs, denEval]
  | cons p ps ih =>
    rw [homCoeffs, coefStep_den, ih, List.length_cons, pow_succ]
    simp only [Int.cast_zero, zero_add, mul_comm]

lemma homCoeffs_num (a b d : ℤ) (cs : List ℤ) {t x : ℝ}
    (hx : (b:ℝ)*(1+t)*x = a+d*t) :
    b * numEval (homCoeffs a b d cs) t =
      denEval (homCoeffs a b d cs) t * intEval cs x := by
  induction cs with
  | nil => simp [homCoeffs, numEval, intEval]
  | cons c ps ih =>
    rw [homCoeffs, coefStep_num, coefStep_den, intEval, ← hx]
    simp only [Int.cast_zero, zero_add]
    linear_combination ((b:ℝ)*(1+t)*x)*ih

lemma numEval_nonneg (cs : List CoefPair) {t : ℝ} (ht : 0 ≤ t)
    (hc : cs.all (fun p => decide (0 ≤ p.1)) = true) : 0 ≤ numEval cs t := by
  induction cs with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [numEval]
    exact add_nonneg (Int.cast_nonneg.mpr hc.1) (mul_nonneg ht (ih hc.2))

/-- The integer test implies nonnegativity on a half-open real interval. -/
theorem poly_on_segment (cs : List ℤ) (a b d : ℤ)
    (hb : 0 < (b:ℝ)) (hc : validCoeffs a b d cs = true)
    {x : ℝ} (hl : a ≤ (b:ℝ)*x) (hr : (b:ℝ)*x < d) : 0 ≤ intEval cs x := by
  let t := ((b:ℝ)*x-a)/(d-b*x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hr).le
  have hx : (b:ℝ)*(1+t)*x = a+d*t := by
    have h : t * (d-b*x) = (b:ℝ)*x-a :=
      div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
    linarith
  have h := mul_nonneg hb.le (numEval_nonneg _ ht hc)
  rw [homCoeffs_num a b d cs hx, homCoeffs_den] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

end
end Stability

