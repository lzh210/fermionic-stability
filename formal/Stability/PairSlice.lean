import Stability.DoubleShift

/-! Form estimates for one pair fiber, allowing opposite center
momenta to carry different charges. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 710000

def halfSum (u v : Momentum → ℂ) (x : Momentum) := (u x + v x)/2
def halfDiff (u v : Momentum → ℂ) (x : Momentum) := (u x-v x)/2

structure PairSlice (ω : ℝ) (u : Momentum → ℂ) : Prop where
  meas : Measurable u
  finite : Integrable (pairDensity ω u)

variable {ω η : ℝ} {u v : Momentum → ℂ}

lemma half_sum_square (u v : Momentum → ℂ) (x : Momentum) :
    ‖halfSum u v x‖^2 + ‖halfDiff u v x‖^2 = (‖u x‖^2+‖v x‖^2)/2 := by
  rw [halfSum,halfDiff,norm_div,norm_div]
  norm_num
  linear_combination (1/4)*parallelogram_law_with_norm ℝ (u x) (v x)

lemma pair_half_measurable (hu : Measurable u) (hv : Measurable v) :
    Measurable (halfSum u v) ∧ Measurable (halfDiff u v) := by
  unfold halfSum halfDiff
  constructor <;> fun_prop

lemma pair_half_slices (hu : PairSlice ω u) (hv : PairSlice ω v) :
    PairSlice ω (halfSum u v) ∧ PairSlice ω (halfDiff u v) := by
  have h {z : Momentum → ℂ} (hm : Measurable z)
      (hle : ∀ x, ‖z x‖^2 ≤ (‖u x‖^2+‖v x‖^2)/2) : PairSlice ω z := by
    refine ⟨hm,?_⟩
    apply ((hu.finite.add hv.finite).div_const 2).mono'
    · apply Measurable.aestronglyMeasurable
      unfold pairDensity pairDiagonal
      fun_prop
    filter_upwards with x
    have hn : 0 ≤ pairDiagonal ω x := Real.sqrt_nonneg _
    simp only [Pi.add_apply,pairDensity,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
    linarith only [mul_le_mul_of_nonneg_left (hle x) hn]
  obtain ⟨hh,hd⟩ := pair_half_measurable hu.meas hv.meas
  exact ⟨h hh fun x => (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (half_sum_square u v x),
    h hd fun x => (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (half_sum_square u v x)⟩

lemma pair_absolute (hu : PairSlice ω u) :
    Integrable (kernelForm (pairKernel ω) u) (volume.prod volume) :=
  (double_signed_bound zero_lt_one hu.meas hu.finite).2.1

lemma pair_regular_value (hu : PairSlice ω u) :
    formValue volume (pairKernel ω) u = ∫ p, mixedPair (pairKernel ω) u u p := by
  rw [Measure.volume_eq_prod]
  exact (form_mixed (pair_absolute hu)).2

lemma mixed_pair_swap (ω : ℝ) (u v : Momentum → ℂ) :
    (∫ p, mixedPair (pairKernel ω) u v p) = ∫ p, mixedPair (pairKernel ω) v u p := by
  rw [Measure.volume_eq_prod,← integral_prod_swap (mixedPair (pairKernel ω) u v)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [mixedPair,pairKernel,Prod.swap,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    add_comm (‖p.2‖^2) (‖p.1‖^2)]
  ring

lemma mixed_pair_halves (ω : ℝ) (u v : Momentum → ℂ) (p : Pair3) :
    mixedPair (pairKernel ω) (halfSum u v) (halfSum u v) p -
      mixedPair (pairKernel ω) (halfDiff u v) (halfDiff u v) p =
    (mixedPair (pairKernel ω) u v p + mixedPair (pairKernel ω) v u p)/2 := by
  simp only [mixedPair,halfSum,halfDiff,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    div_eq_mul_inv,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  norm_num
  ring

theorem pair_slice_parity (hω : 0 ≤ ω) (hu : PairSlice ω u) (hv : PairSlice ω v) :
    (∫ p, mixedPair (pairKernel ω) u v p) =
    formValue volume (pairKernel ω) (halfSum u v) -
      formValue volume (pairKernel ω) (halfDiff u v) := by
  obtain ⟨he,ho⟩ := pair_half_slices hu hv
  have h (x y : Momentum → ℂ) (hx : PairSlice ω x) (hy : PairSlice ω y) :=
    (pair_mixed_bound hω hx.meas hy.meas hx.finite hy.finite).1
  rw [pair_regular_value he,pair_regular_value ho,← integral_sub (h _ _ he he) (h _ _ ho ho)]
  simp_rw [mixed_pair_halves]
  rw [integral_div,integral_add (h _ _ hu hv) (h _ _ hv hu),mixed_pair_swap ω v u]
  ring

theorem pair_slice_order (hu : PairSlice ω u) (hv : PairSlice η u) (h : ω^2 ≤ η^2) :
    formValue volume (pairKernel η) u ≤ formValue volume (pairKernel ω) u := by
  have hz := pair_gram_order ω (show 0 ≤ 2*η^2-2*ω^2 by linarith)
  have he : (fun p => pairKernel ω p - 1/(2*π^2*(pairDenom ω p+(2*η^2-2*ω^2)))) =
      fun p => pairKernel ω p - pairKernel η p := by
    funext p
    rw [pairDenom,show ‖p.1‖^2+‖p.2‖^2+2*ω^2+(2*η^2-2*ω^2) =
      ‖p.1‖^2+‖p.2‖^2+2*η^2 by ring]
    rfl
  rw [he] at hz
  have hd := hz _ hu.meas
  rw [form_sub (pair_absolute hu) (pair_absolute hv)] at hd
  exact sub_nonneg.mp hd

end
end Stability
