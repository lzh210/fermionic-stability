import Stability.PolyAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A rational integral check. A witness lists polynomial primitives on consecutive
subintervals. Both differentiation and comparisons with the rational function
are verified by the kernel. Domain endpoints are integer multiples of 1/320.
-/
open Set MeasureTheory
namespace Stability

structure RationalRow where
  num : IntPoly
  den : IntPoly

structure PrimitivePiece where
  right : ℤ
  coeffs : IntPoly
  scale : ℤ
  cost : ℤ

def eval320 (n : ℤ) : IntPoly → ℤ
  | [] => 0
  | c::cs => c*320^(cs.length+1) + n*eval320 n cs

def areaScale : ℤ := 134400000000

def diffRow (f : RationalRow) (p : PrimitivePiece) :=
  polyDiff (polyTimes f.den (polyD p.coeffs)) (polyScale p.scale f.num)

def splitOK (l r : ℤ) (cs : IntPoly) :=
  validCoeffs (2*l) 640 (l+r) cs && validCoeffs (l+r) 640 (2*r) cs

def pieceOK (f : RationalRow) (l : ℤ) (p : PrimitivePiece) : Bool :=
  decide (l < p.right) && decide (0 < p.scale) &&
  decide (eval320 l p.coeffs = 0) &&
  decide (areaScale * eval320 p.right p.coeffs ≤
    p.cost * (p.scale * 320^p.coeffs.length)) && splitOK l p.right (diffRow f p)

def chainOK (f : RationalRow) (r : ℤ) : ℤ → List PrimitivePiece → Bool
  | l, [] => decide (l = r)
  | l, p::ps => pieceOK f l p && chainOK f r p.right ps

def totalCost : List PrimitivePiece → ℤ
  | [] => 0
  | p::ps => p.cost + totalCost ps

def denOK (f : RationalRow) (l r : ℤ) : Bool :=
  validCoeffs l 320 r (polyDiff f.den (polyConst 1))

def areaOK (f : RationalRow) (l r : ℤ) (ps : List PrimitivePiece) (budget : ℤ) : Bool :=
  decide (l < r) && denOK f l r && chainOK f r l ps && decide (totalCost ps ≤ budget)

noncomputable section

def cut (a : ℤ) := (a:ℝ)/320

def rowValue (f : RationalRow) (s : ℝ) := intEval f.num s / intEval f.den s

def rowIntegral (f : RationalRow) (l r : ℤ) :=
  ∫ s in (cut l)..(cut r), rowValue f s

lemma cut_strict {l r : ℤ} (h : l < r) : cut l < cut r := by
  unfold cut
  gcongr

lemma eval320_cast (cs : IntPoly) (n : ℤ) :
    (eval320 n cs : ℝ) = 320^cs.length * intEval cs (cut n) := by
  induction cs with
  | nil => simp [eval320,intEval]
  | cons c cs ih =>
    simp only [eval320, intEval, ih, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, List.length_cons, pow_succ, cut]
    ring

lemma poly_closed (cs : IntPoly) (a b d : ℤ) (hb : 0 < (b:ℝ)) (had : (a:ℝ) < d)
    (hc : validCoeffs a b d cs = true) {s : ℝ} (hl : a ≤ (b:ℝ)*s) (hr : (b:ℝ)*s ≤ d) :
    0 ≤ intEval cs s := by
  have ha : (a:ℝ)/b < d/(b:ℝ) := by gcongr
  have hi : Ico ((a:ℝ)/b) (d/(b:ℝ)) ⊆ {x | 0 ≤ intEval cs x} := by
    intro x hx
    apply poly_on_segment cs a b d hb hc
    · rw [mul_comm]; exact (div_le_iff₀ hb).mp hx.1
    · rw [mul_comm]; exact (lt_div_iff₀ hb).mp hx.2
  have hh := closure_minimal hi (isClosed_le continuous_const (intEval_continuous cs))
  rw [closure_Ico ha.ne] at hh
  apply hh
  rw [mem_Icc, div_le_iff₀ hb, le_div_iff₀ hb, mul_comm s]
  exact ⟨hl,hr⟩

lemma den_pos {f : RationalRow} {l r : ℤ} (hlt : l < r) (hc : denOK f l r = true)
    {s : ℝ} (hs : s ∈ Icc (cut l) (cut r)) : 0 < intEval f.den s := by
  simp only [mem_Icc, cut] at hs
  have hh := poly_closed (polyDiff f.den (polyConst 1)) l 320 r
    (by norm_num) (by exact_mod_cast hlt) hc (s:=s)
    (by norm_num; linarith) (by norm_num; linarith)
  simp only [intEval_diff, intEval_const, Int.cast_one] at hh
  linarith

lemma split_nonneg {l r : ℤ} {cs : IntPoly} (hlt : l < r) (hc : splitOK l r cs = true)
    {s : ℝ} (hs : s ∈ Icc (cut l) (cut r)) : 0 ≤ intEval cs s := by
  simp only [mem_Icc, cut] at hs
  simp only [splitOK, Bool.and_eq_true] at hc
  have hl : (l:ℝ) < r := by exact_mod_cast hlt
  rcases le_total (640*s) ((l:ℝ)+r) with h|h
  · apply poly_closed cs (2*l) 640 (l+r) (by norm_num) _ hc.1
    all_goals push_cast; linarith
  · apply poly_closed cs (l+r) 640 (2*r) (by norm_num) _ hc.2
    all_goals push_cast; linarith

lemma piece_integral {f : RationalRow} {l : ℤ} {p : PrimitivePiece}
    (hc : pieceOK f l p = true)
    (hd : ∀ s ∈ Icc (cut l) (cut p.right), 0 < intEval f.den s) :
    rowIntegral f l p.right ≤ (p.cost : ℝ)/areaScale := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hlt,hm⟩,hl⟩,hr⟩,hp⟩ := hc
  have h := (cut_strict hlt).le
  have h₁ : 0 < (p.scale:ℝ) := by exact_mod_cast hm
  have h₂ : 0 < (areaScale:ℝ) := by norm_num [areaScale]
  have hF : ContinuousOn (rowValue f) (uIcc (cut l) (cut p.right)) := by
    rw [uIcc_of_le h]
    exact (intEval_continuous _).continuousOn.div (intEval_continuous _).continuousOn
      (fun s hs => (hd s hs).ne')
  let g := fun s => intEval (polyD p.coeffs) s / (p.scale:ℝ)
  have hg : Continuous g := (intEval_continuous _).div_const _
  have hcmp : rowIntegral f l p.right ≤ ∫ s in (cut l)..(cut p.right), g s := by
    apply intervalIntegral.integral_mono_on h hF.intervalIntegrable (hg.intervalIntegrable _ _)
    intro s hs
    rw [rowValue, show g s = _ from rfl, div_le_div_iff₀ (hd s hs) h₁]
    have hz := split_nonneg hlt hp hs
    rw [diffRow,intEval_diff,intEval_times,intEval_scale] at hz
    linarith
  have hder (s : ℝ) : HasDerivAt (fun x => intEval p.coeffs x / (p.scale:ℝ)) (g s) s :=
    (intEval_derivative _ _).div_const _
  apply hcmp.trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hg.intervalIntegrable _ _)]
  have hleft : (eval320 l p.coeffs : ℝ) = 0 := by exact_mod_cast hl
  rw [eval320_cast, mul_eq_zero] at hleft
  rw [hleft.resolve_left (by positivity),zero_div,sub_zero,div_le_div_iff₀ h₁ h₂]
  have hright : (areaScale:ℝ)*eval320 p.right p.coeffs ≤
      (p.cost:ℝ)*(p.scale*320^p.coeffs.length) := by exact_mod_cast hr
  rw [eval320_cast] at hright
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<320^p.coeffs.length)
  linarith


lemma chain_le {f : RationalRow} {l r : ℤ} {ps : List PrimitivePiece}
    (hc : chainOK f r l ps = true) : cut l ≤ cut r := by
  induction ps generalizing l with
  | nil =>
    simp only [chainOK, decide_eq_true_eq] at hc
    exact le_of_eq (congrArg cut hc)
  | cons p ps ih =>
    simp only [chainOK,Bool.and_eq_true] at hc
    have hlt := hc.1
    simp only [pieceOK,Bool.and_eq_true,decide_eq_true_eq] at hlt
    exact (cut_strict hlt.1.1.1.1).le.trans (ih hc.2)

lemma row_integrable {f : RationalRow} {a b : ℤ} (hab : cut a ≤ cut b)
    (hd : ∀ s ∈ Icc (cut a) (cut b), 0 < intEval f.den s) :
    IntervalIntegrable (rowValue f) volume (cut a) (cut b) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (intEval_continuous _).continuousOn.div (intEval_continuous _).continuousOn
    (fun s hs => (hd s hs).ne')

lemma chain_integral {f : RationalRow} {l r : ℤ} {ps : List PrimitivePiece}
    (hc : chainOK f r l ps = true)
    (hd : ∀ s ∈ Icc (cut l) (cut r), 0 < intEval f.den s) :
    rowIntegral f l r ≤ (totalCost ps : ℝ)/areaScale := by
  induction ps generalizing l with
  | nil =>
    simp only [chainOK, decide_eq_true_eq] at hc
    simp [rowIntegral, hc, totalCost]
  | cons p ps ih =>
    simp only [chainOK,Bool.and_eq_true] at hc
    have hlt := hc.1
    simp only [pieceOK,Bool.and_eq_true,decide_eq_true_eq] at hlt
    have hl := (cut_strict hlt.1.1.1.1).le
    have hr := chain_le hc.2
    have hd₁ (s : ℝ) (hs : s ∈ Icc (cut l) (cut p.right)) :=
      hd s ⟨hs.1,hs.2.trans hr⟩
    have hd₂ (s : ℝ) (hs : s ∈ Icc (cut p.right) (cut r)) :=
      hd s ⟨hl.trans hs.1,hs.2⟩
    rw [rowIntegral, ← intervalIntegral.integral_add_adjacent_intervals
      (row_integrable hl hd₁) (row_integrable hr hd₂),totalCost,Int.cast_add,add_div]
    exact add_le_add (piece_integral hc.1 hd₁) (ih hc.2 hd₂)

/-- The check covers the continuum interval, including the joins. -/
theorem area_bound (f : RationalRow) (l r : ℤ) (ps : List PrimitivePiece) (n : ℤ)
    (hc : areaOK f l r ps n = true) :
    rowIntegral f l r ≤ (n:ℝ)/areaScale := by
  simp only [areaOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hlt,hden⟩,hp⟩,hn⟩ := hc
  have h := chain_integral hp (fun _ hs => den_pos hlt hden hs)
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hn)
    (by norm_num [areaScale]))

end
end Stability

