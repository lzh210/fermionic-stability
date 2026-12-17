import Stability.TrioForm

/-! A divided difference and its confluent value. The exact Schur
remainder of a product of two free resolvents computes the increment
of the charge form and the norm of the singular vector. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

def trioKernel (a m n : ℝ) (p : Pair3) := 1/(trioEnergy a m p * trioEnergy a n p)
def trioRow (a m n : ℝ) (x : Momentum) := 2*π^2/(singleD a m x + singleD a n x)
def trioGap (a m n : ℝ) (u : Vector3) (p : Pair3) :=
  trioKernel a m n p * ‖trioJump u p‖^2

variable {a m n : ℝ} {u : Momentum → ℂ}

lemma trio_energy_lower (ha : 0 < a) (hb : a < 1) (m : ℝ) (p : Pair3) :
    m ≤ trioEnergy a m p := by
  have hp := sub_pos.mpr hb
  exact le_add_of_nonneg_left
    ((show 0 ≤ (1-a)*(‖p.1‖^2+‖p.2‖^2) by positivity).trans (trimer_kinetic_lower ha _ _))

lemma trio_energy_pos (P : LabPoint) (p : Pair3) : 0 < trioEnergy P.a P.μ p :=
  P.shift.trans_le (trio_energy_lower P.pos P.small _ p)

lemma trio_energy_square (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (x y : Momentum) :
    trioEnergy a m (x,y) = ‖y+a • x‖^2+(singleD a m x)^2 := by
  rw [trioEnergy,trimerKinetic,norm_add_sq_real,norm_smul,real_inner_smul_right,
    real_inner_comm y x,Real.norm_of_nonneg ha.le,trio_D_sq ha hb hm]
  ring

lemma trio_energy_swap (a m : ℝ) (p : Pair3) : trioEnergy a m p.swap = trioEnergy a m p := by
  simp only [trioEnergy,Prod.swap,trimerKinetic,real_inner_comm p.2 p.1,add_comm (‖p.2‖^2) (‖p.1‖^2)]

lemma trio_kernel_nonneg (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hn : 0 < n)
    (p : Pair3) : 0 ≤ trioKernel a m n p :=
  div_nonneg zero_le_one (mul_nonneg (hm.trans (trio_energy_lower ha hb _ _))
    (hn.le.trans (trio_energy_lower ha hb _ _)))

lemma trio_kernel_exact (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hn : 0 < n) :
    ExactRow volume (trioKernel a m n) (fun _ => 1) (trioRow a m n) := by
  refine ⟨by unfold trioKernel trioEnergy trimerKinetic; fun_prop,measurable_const,?_,
    trio_kernel_nonneg ha hb hm hn,fun _ => zero_le_one,
    Eventually.of_forall fun _ => zero_lt_one,?_⟩
  · intro x y
    rw [trioKernel,trioKernel,← trio_energy_swap a m (x,y),← trio_energy_swap a n (x,y)]
    rfl
  filter_upwards with x
  obtain ⟨hi,hv⟩ := resolvent_integral (a:=singleD a m x) (Real.sqrt_nonneg _)
    ((Real.sqrt_pos.mpr hn).trans_le (trio_D_lower ha hb _ x))
  have he : (fun y => |trioKernel a m n (x,y)| * 1) =
      fun y => resolventProduct (singleD a m x) (singleD a n x) (y + a • x) := by
    funext y
    rw [mul_one,abs_of_nonneg (trio_kernel_nonneg ha hb hm hn _),trioKernel,
      trio_energy_square ha hb hm,trio_energy_square ha hb hn.le]
    rfl
  rw [he,mul_one]
  exact ⟨hi.comp_add_right _, (integral_add_right_eq_self _ _).trans hv⟩

lemma trio_row_bounds (ha : 0 < a) (hb : a < 1) (m : ℝ) (hn : 0 < n)
    (hu : Measurable u) (hi : Integrable (fun x => ‖u x‖^2)) :
    Integrable (fun x => trioRow a m n x * ‖u x‖^2) ∧
    singleCost (trioRow a m n) u ≤ 2*π^2/(√m+√n) * massNorm u := by
  have hp : 0 < √m + √n := by positivity
  have hh (x : Momentum) : trioRow a m n x * ‖u x‖^2 ≤ 2*π^2/(√m+√n)*‖u x‖^2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hp
        (add_le_add (trio_D_lower ha hb m x) (trio_D_lower ha hb n x))) (sq_nonneg _)
  have hj : Integrable (fun x => trioRow a m n x * ‖u x‖^2) := by
    apply (hi.const_mul (2*π^2/(√m+√n))).mono'
    · apply Measurable.aestronglyMeasurable; unfold trioRow singleD; fun_prop
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg
      (by unfold trioRow singleD; positivity : 0 ≤ trioRow a m n x * ‖u x‖^2)]
    exact hh x
  refine ⟨hj,?_⟩
  rw [singleCost,massNorm,← integral_const_mul]
  exact integral_mono hj (hi.const_mul _) hh

theorem trio_gap_identity (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hn : 0 < n)
    (hu : Measurable u) (hi : Integrable (fun x => ‖u x‖^2)) :
    Integrable (trioGap a m n u) ∧
    (∫ p, trioGap a m n u p) = 2 * (singleCost (trioRow a m n) u -
      ∫ p, mixedPair (trioKernel a m n) u u p) ∧
    (∫ p, trioGap a m n u p) ≤ 4*singleCost (trioRow a m n) u := by
  have h := trio_kernel_exact ha hb hm hn
  have hr := (trio_row_bounds ha hb m hn hu hi).1
  obtain ⟨hi',hj,hk⟩ := exact_schur h hu hu hr hr
  have he : trioGap a m n u = fun p =>
      2 * schurRemainder (trioKernel a m n) (fun _ => 1) u u p := by
    funext p
    simp only [trioGap,trioJump,schurRemainder,mixedCost,inv_one,one_smul,
      norm_sub_rev (u p.2) (u p.1)]
    ring
  have hv : (∫ p, trioGap a m n u p) = 2 * (singleCost (trioRow a m n) u -
      ∫ p, mixedPair (trioKernel a m n) u u p) := by
    rw [he,integral_const_mul,Measure.volume_eq_prod,hk,singleCost]
    ring
  refine ⟨by rw [he]; exact hj.const_mul _,hv,?_⟩
  obtain ⟨hg,hv'⟩ := schur_average_integral h hu hu hr hr
  have hb' := integral_mono_ae hi'.neg hg (by
    filter_upwards [mixed_domination h u u] with p hp
    rw [Pi.neg_apply]
    exact (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans hp))
  simp only [Pi.neg_apply,integral_neg,hv'] at hb'
  rw [hv,singleCost,Measure.volume_eq_prod]
  linarith only [hb']

end
end Stability

