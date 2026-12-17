import Stability.PairTrial

/-! Closure of the two weighted domains under linear combinations.
The form values below use the real scalar structure on complex charges. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 680000

variable {X : Type*} [MeasureSpace X] {w : X → ℝ} {u v : X → ℂ}

lemma weighted_add (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun x => w x*‖u x‖^2)) (hj : Integrable (fun x => w x*‖v x‖^2)) :
    Integrable (fun x => w x*‖(u+v) x‖^2) := by
  apply ((hi.add hj).const_mul 2).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with x
  have h : ‖u x+v x‖^2 ≤ 2*(‖u x‖^2+‖v x‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖u x‖-‖v x‖)])
  simp only [Pi.add_apply, Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn x) (sq_nonneg _))]
  linarith only [mul_le_mul_of_nonneg_left h (hn x)]

lemma weighted_smul (a : ℝ) (hi : Integrable (fun x => w x*‖u x‖^2)) :
    Integrable (fun x => w x*‖(a • u) x‖^2) := by
  apply (hi.const_mul (a^2)).congr
  filter_upwards with x
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma weighted_sub (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun x => w x*‖u x‖^2)) (hj : Integrable (fun x => w x*‖v x‖^2)) :
    Integrable (fun x => w x*‖(u-v) x‖^2) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ v]
  exact weighted_add hw hn hu (by change Measurable fun x => (-1:ℝ) • v x; fun_prop) hi (weighted_smul _ hj)

lemma base_smul {b : ℝ} {u : Pair3 → ℂ} (a : ℝ) (hu : BaseCharge b u) : BaseCharge b (a • u) :=
  ⟨by change Measurable fun x => a • u x; have := hu.meas; fun_prop,weighted_smul (w:=homD b) (u:=u) a hu.finite⟩

lemma base_add {b : ℝ} {u v : Pair3 → ℂ} (hu : BaseCharge b u) (hv : BaseCharge b v) :
    BaseCharge b (u+v) :=
  ⟨hu.meas.add hv.meas,
    weighted_add (homD_measurable b) (homD_nonneg b) hu.meas hv.meas hu.finite hv.finite⟩

lemma base_sub {b : ℝ} {u v : Pair3 → ℂ} (hu : BaseCharge b u) (hv : BaseCharge b v) :
    BaseCharge b (u-v) :=
  ⟨hu.meas.sub hv.meas,
    weighted_sub (homD_measurable b) (homD_nonneg b) hu.meas hv.meas hu.finite hv.finite⟩

lemma pair_slice_sub {ω : ℝ} {u v : Momentum → ℂ} (hu : PairSlice ω u) (hv : PairSlice ω v) :
    PairSlice ω (u-v) := by
  refine ⟨hu.meas.sub hv.meas,?_⟩
  exact weighted_sub (w:=pairDiagonal ω) (by unfold pairDiagonal; fun_prop)
    (fun _ => sqrt_nonneg _) hu.meas hv.meas hu.finite hv.finite

lemma cost6_smul (w : Pair3 → ℝ) (u : Charge) (a : ℝ) : cost6 w (a • u) = a^2 * cost6 w u := by
  rw [cost6,cost6,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

omit [MeasureSpace X] in
lemma mixed_diff (K : X × X → ℝ) (u v : X → ℂ) (p : X × X) :
    mixedPair K (u-v) (u-v) p = mixedPair K u u p + mixedPair K v v p -
      (mixedPair K u v p + mixedPair K v u p) := by
  simp only [mixedPair,Pi.sub_apply,map_sub,sub_mul,mul_sub,Complex.sub_re]
  ring

end
end Stability
