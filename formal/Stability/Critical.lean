import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
The scalar trimer threshold in the variable r = a / sqrt (1 - a^2).
All decimal constants below are rational numbers. No interval oracle is used.
-/
open Set Real
namespace Stability
noncomputable section

def row (r : ℝ) : ℝ := 2 * (1 + r^2) * (r - arctan r) / (π * r^2)

def ratio (r : ℝ) : ℝ := r^2 + r * √(1 + r^2)

def poly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => poly n x + (-1 : ℝ)^n * x^(2*n+1) / (2*(n:ℝ)+1)

lemma poly_zero (n : ℕ) : poly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly, ih]

lemma poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poly n) ((1 - (-1 : ℝ)^n * x^(2*n)) / (1 + x^2)) x := by
  induction n with
  | zero => simpa [poly] using (hasDerivAt_const x (0:ℝ))
  | succ n ih =>
    have h := ih.add ((((hasDerivAt_id' x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const
      (2*(n:ℝ)+1))
    change HasDerivAt (fun x => poly n x + (-1 : ℝ)^n * x^(2*n+1) / (2*(n:ℝ)+1)) _ _
    convert h using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Nat.mul_succ, pow_succ (-1:ℝ), pow_add]
    field_simp
    ring

lemma poly_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n * (arctan x - poly n x) := by
  let f : ℝ → ℝ := fun t => (-1:ℝ)^n * (arctan t - poly n t)
  have h (t : ℝ) : HasDerivAt f (t^(2*n) / (1 + t^2)) t := by
    have hd := ((hasDerivAt_arctan t).sub (poly_deriv n t)).const_mul ((-1:ℝ)^n)
    convert hd using 1
    have h1 : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    linear_combination -t^(2*n) * h1
  have hf : Monotone f := monotone_of_deriv_nonneg
    (fun t => (h t).differentiableAt) (fun t => by
      rw [(h t).deriv, pow_mul]; positivity)
  have hh := hf hx
  simpa [f, poly_zero] using hh

theorem row_strict : StrictMonoOn row (Ioi 0) := by
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt row (2 * (x^3 - 2*(x - arctan x)) / (π * x^3)) x := by
    have h := hasDerivAt_id' x
    have sq := h.pow 2
    have den : π * x^2 ≠ 0 := by positivity
    have H := ((((sq.const_add 1).const_mul 2).mul
      (h.sub (hasDerivAt_arctan x))).div (sq.const_mul π) den)
    unfold row
    convert H using 1
    norm_num
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun x hx => (hd hx).continuousAt.continuousWithinAt
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [(hd hp).deriv]
  have h := poly_error 2 hp.le
  norm_num [poly] at h
  have : 0 < x^3 - 2*(x-arctan x) := by linarith [pow_pos hp 3]
  positivity

theorem ratio_strict : StrictMonoOn ratio (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hsq : x^2 < y^2 := by gcongr
  unfold ratio
  exact add_lt_add_of_lt_of_le hsq (by gcongr)

theorem ratio_identity {r : ℝ} (h : 0 < r) :
    let a := r / √(1+r^2)
    a / (1-a) = ratio r := by
  dsimp [ratio]
  have hr : r < √(1+r^2) := by
    rw [← Real.sqrt_sq h.le]
    gcongr
    nlinarith [Real.sq_sqrt (sq_nonneg r)]
  have ha : 0 < 1-r/√(1+r^2) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hr)
  field_simp
  rw [div_eq_iff (sub_pos.mpr hr).ne']
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)]

def low : ℝ := 2.56170718852082
def high : ℝ := 2.56170718852083

set_option maxHeartbeats 1200000 in
theorem row_low : row low < 1 := by
  have hp : 0 < low := by norm_num [low]
  have e := poly_error 17 (inv_pos.mpr hp).le
  rw [arctan_inv_of_pos hp] at e
  unfold row
  rw [div_lt_iff₀ (by positivity)]
  norm_num [poly, low] at e ⊢
  linarith only [e, Real.pi_gt_d20]

set_option maxHeartbeats 1200000 in
theorem row_high : 1 < row high := by
  have hp : 0 < high := by norm_num [high]
  have e := poly_error 18 (inv_pos.mpr hp).le
  rw [arctan_inv_of_pos hp] at e
  unfold row
  rw [lt_div_iff₀ (by positivity)]
  norm_num [poly, high] at e ⊢
  linarith only [e, Real.pi_lt_d20]

theorem root_exists_unique : ∃! r : ℝ, 0 < r ∧ row r = 1 := by
  have hl : 0 < low := by norm_num [low]
  have hcont : ContinuousOn row (Icc low high) := by
    unfold row
    apply ContinuousOn.div (ContinuousOn.mul (by fun_prop) (continuousOn_id.sub Real.continuous_arctan.continuousOn)) (by fun_prop)
    intro x hx
    have : 0 < x := hl.trans_le hx.1
    positivity
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show low ≤ high by norm_num [low,high])
    hcont (show 1 ∈ Icc (row low) (row high) from ⟨row_low.le,row_high.le⟩)
  have hr0 := hl.trans_le hr.1
  exact ⟨r,⟨hr0,he⟩,fun y hy => row_strict.injOn hy.1 hr0 (hy.2.trans he.symm)⟩

theorem root_bound {r : ℝ} (hr : 0 < r) (he : row r = 1) :
    13.6069656978993 < ratio r ∧ ratio r < 13.6069656978995 := by
  have hl : 0 < low := by norm_num [low]
  have hh : 0 < high := by norm_num [high]
  have h₁ : low < r := by
    by_contra! h
    exact row_low.not_ge (he ▸ row_strict.monotoneOn hr hl h)
  have h₂ : r < high := by
    by_contra! h
    have := row_strict.monotoneOn hh hr h
    linarith [row_high]
  constructor
  · refine lt_trans ?_ (ratio_strict hl hr h₁)
    unfold ratio
    rw [← sub_lt_iff_lt_add', mul_comm low _, ← div_lt_iff₀ hl, Real.lt_sqrt (by norm_num [low])]
    norm_num [low]
  · refine lt_trans (ratio_strict hr hh h₂) ?_
    unfold ratio
    rw [← lt_sub_iff_add_lt', mul_comm high _, ← lt_div_iff₀ hh, Real.sqrt_lt (by positivity) (by norm_num [high])]
    norm_num [high]

end
end Stability
