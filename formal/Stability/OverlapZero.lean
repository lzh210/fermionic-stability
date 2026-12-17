import Stability.TwoResolvents

/-! The resolvent convolution and a formula with a bounded multiplier. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 670000

def massKernel (m n d : ℝ) (z : ℝ × Momentum) :=
  propagator 0 (mixMass m n d z.1) z.2 ^ 2

variable {m n d : ℝ}

lemma mass_kernel_slice (hm : 0 < m) (hn : 0 < n) (d : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => massKernel m n d (t,x)) ∧
    (∫ x, massKernel m n d (t,x)) = π^2/mixMass m n d t := by
  simp only [massKernel]
  exact prop_square_integral 0 (mix_mass_pos hm hn ht d)

lemma mass_kernel_integrable (hm : 0 < m) (hn : 0 < n) (d : ℝ) :
    Integrable (massKernel m n d) (massMeasure.prod volume) := by
  have hh : Measurable (massKernel m n d) := by
    unfold massKernel propagator propDen mixMass massPoly
    fun_prop
  apply (integrable_prod_iff hh.aestronglyMeasurable).mpr
  refine ⟨mass_parameter_range.mono fun _ ht => (mass_kernel_slice hm hn d ht).1,?_⟩
  apply (mass_area hm hn d).1.congr
  filter_upwards [mass_parameter_range] with t ht
  rw [← (mass_kernel_slice hm hn d ht).2]
  exact integral_congr_ae (Eventually.of_forall fun _ => (Real.norm_of_nonneg (sq_nonneg _)).symm)

lemma prop_mix_joint (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    Integrable (Function.uncurry (propMix p q m n)) (volume.prod massMeasure) := by
  have hh : Measurable (Function.uncurry (propMix p q m n)) := by
    unfold Function.uncurry propMix propDen; fun_prop
  apply (integrable_prod_iff' hh.aestronglyMeasurable).mpr
  refine ⟨mass_parameter_range.mono fun _ ht => (prop_mix_spatial p q hm hn ht).1,?_⟩
  apply (mass_area hm hn ‖p-q‖).1.congr
  filter_upwards [mass_parameter_range] with t ht
  rw [← (prop_mix_spatial p q hm hn ht).2]
  apply integral_congr_ae
  filter_upwards with x
  exact (Real.norm_of_nonneg (one_div_nonneg.mpr (sq_nonneg _))).symm

theorem prop_overlap_zero (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    Integrable (propProd p q m n) ∧ (∫ x, propProd p q m n x) = overlap0 m n ‖p-q‖ := by
  have hi := prop_mix_joint p q hm hn
  have he : propProd p q m n = fun x => ∫ t, propMix p q m n x t ∂massMeasure :=
    funext fun x => (prop_product_integral p q hm hn x).2.symm
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,← (mass_area hm hn ‖p-q‖).2]
  exact integral_congr_ae (mass_parameter_range.mono fun _ ht => (prop_mix_spatial p q hm hn ht).2)

lemma overlap_zero_pos (hm : 0 < m) (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) :
    0 < overlap0 m n d := by
  rcases hd.eq_or_lt with h|h
  · rw [← h,overlap0,atanQuot,if_pos rfl]
    positivity
  rw [overlap0,atanQuot,if_neg h.ne']
  exact mul_pos (by positivity) (div_pos (arctan_pos.mpr (by positivity)) h)

lemma shifted_mass_kernel (p q x : Momentum) (hm : 0 < m) (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    propMix p q m n (x+mixPoint p q t) t = massKernel m n ‖p-q‖ (t,x) := by
  rw [propMix,prop_mix_square p q _ hm hn ht,massKernel,propagator,div_pow,one_pow]
  simp only [propDen,add_sub_cancel_right,sub_zero]

theorem prop_moment_bounded (p q : Momentum) (hm : 0 < m) (hn : 0 < n)
    {w : Momentum → ℝ} (hw : Measurable w) (hB : ∃ C, ∀ x, ‖w x‖ ≤ C) :
    Integrable (fun x => w x * propProd p q m n x) ∧
    Integrable (fun z => w (z.2+mixPoint p q z.1) * massKernel m n ‖p-q‖ z)
      (massMeasure.prod volume) ∧
    (∫ x, w x * propProd p q m n x) =
      ∫ z, w (z.2+mixPoint p q z.1) * massKernel m n ‖p-q‖ z ∂massMeasure.prod volume := by
  refine ⟨(prop_overlap_zero p q hm hn).1.bdd_mul hw.aestronglyMeasurable hB,?_⟩
  have hj := prop_mix_joint p q hm hn
  obtain ⟨C,hC⟩ := hB
  have hi : Integrable (Function.uncurry (fun x t => w x*propMix p q m n x t))
      (volume.prod massMeasure) :=
    hj.bdd_mul (hw.comp measurable_fst).aestronglyMeasurable ⟨C,fun z => hC z.1⟩
  have hs : Measurable (fun z : ℝ × Momentum => w (z.2+mixPoint p q z.1)) := by
    unfold mixPoint; fun_prop
  have hk := (mass_kernel_integrable hm hn ‖p-q‖).bdd_mul hs.aestronglyMeasurable ⟨C,fun _ => hC _⟩
  refine ⟨hk,?_⟩
  have he (x : Momentum) : w x * propProd p q m n x = ∫ t, w x*propMix p q m n x t ∂massMeasure := by
    rw [integral_const_mul,(prop_product_integral p q hm hn x).2]
  simp_rw [he]
  rw [integral_integral_swap hi,integral_prod _ hk]
  apply integral_congr_ae
  filter_upwards [mass_parameter_range] with t ht
  rw [← integral_add_right_eq_self (fun x => w x*propMix p q m n x t) (mixPoint p q t)]
  simp only [shifted_mass_kernel p q _ hm hn ht]

end
end Stability
