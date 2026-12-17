import Stability.FeynmanMass

/-! The zeroth moment of two translated free resolvents, including
coincident centers. All integrals have the unnormalized Lebesgue measure. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

abbrev massMeasure := (volume : Measure ℝ).restrict (Ioc 0 1)
def propDen (p : Momentum) (m : ℝ) (x : Momentum) := ‖x-p‖^2+m^2
def propagator (p : Momentum) (m : ℝ) (x : Momentum) := 1/propDen p m x
def mixPoint (p q : Momentum) (t : ℝ) := t • p+(1-t) • q
def propMix (p q : Momentum) (m n : ℝ) (x : Momentum) (t : ℝ) :=
  1/(t*propDen p m x+(1-t)*propDen q n x)^2
def propProd (p q : Momentum) (m n : ℝ) (x : Momentum) :=
  propagator p m x * propagator q n x

lemma mass_parameter_range : ∀ᵐ t ∂massMeasure, t ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)

lemma two_denominators {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    Integrable (fun t => 1/(t*A+(1-t)*B)^2) massMeasure ∧
    (∫ t, 1/(t*A+(1-t)*B)^2 ∂massMeasure) = 1/(A*B) := by
  let f := fun t : ℝ => t/(B*(t*A+(1-t)*B))
  have hpos (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : 0 < t*A+(1-t)*B := by
    rw [uIcc_of_le zero_le_one] at ht
    have hn := sub_nonneg.mpr ht.2
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h] using hb
    positivity
  have der (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (1/(t*A+(1-t)*B)^2) t := by
    have hp := hpos t ht
    have h := hasDerivAt_id' t
    have hl := (h.mul_const A).add ((h.const_sub 1).mul_const B)
    unfold f
    convert h.div (hl.const_mul B) (by change B*(t*A+(1-t)*B) ≠ 0; positivity) using 1
    norm_num
    field_simp
    ring
  have hi : ContinuousOn (fun t => 1/(t*A+(1-t)*B)^2) (uIcc 0 1) :=
    continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero 2 (hpos t ht).ne')
  refine ⟨hi.intervalIntegrable.1,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der hi.intervalIntegrable]
  simp [f,mul_comm]

variable {m n d t : ℝ}

lemma prop_den_pos (p : Momentum) (hm : 0 < m) (x : Momentum) : 0 < propDen p m x := by
  unfold propDen; positivity

lemma prop_positive (p : Momentum) (hm : 0 < m) (x : Momentum) : 0 < propagator p m x :=
  one_div_pos.mpr (prop_den_pos p hm x)

lemma prop_product_integral (p q : Momentum) (hm : 0 < m) (hn : 0 < n) (x : Momentum) :
    Integrable (propMix p q m n x) massMeasure ∧
    (∫ t, propMix p q m n x t ∂massMeasure) = propProd p q m n x := by
  obtain ⟨hi,hv⟩ := two_denominators (prop_den_pos p hm x) (prop_den_pos q hn x)
  exact ⟨hi,hv.trans (by rw [propProd,propagator,propagator,one_div,one_div,one_div,mul_inv])⟩

lemma prop_mix_square (p q x : Momentum) (hm : 0 < m) (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) 1) :
    t*propDen p m x+(1-t)*propDen q n x =
      propDen (mixPoint p q t) (mixMass m n ‖p-q‖ t) x := by
  simp only [propDen,mix_mass_sq hm hn ht,massPoly,mixPoint,norm_sub_sq_real,
    norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma prop_square_integral (p : Momentum) (hm : 0 < m) :
    Integrable (fun x => propagator p m x ^ 2) ∧
    (∫ x, propagator p m x ^ 2) = π^2/m := by
  have he : (fun x => propagator p m x ^ 2) = fun x => resolventProduct m m (x-p) := by
    funext x
    rw [propagator,propDen,resolventProduct,div_pow,one_pow,sq (‖x-p‖^2+m^2)]
  obtain ⟨hi,hv⟩ := resolvent_integral hm.le hm
  rw [he]
  refine ⟨hi.comp_sub_right p,?_⟩
  rw [integral_sub_right_eq_self,hv]
  field_simp
  ring

lemma prop_mix_spatial (p q : Momentum) (hm : 0 < m) (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => propMix p q m n x t) ∧
    (∫ x, propMix p q m n x t) = π^2/mixMass m n ‖p-q‖ t := by
  have he : (fun x => propMix p q m n x t) =
      fun x => propagator (mixPoint p q t) (mixMass m n ‖p-q‖ t) x ^ 2 := by
    funext x
    rw [propMix,prop_mix_square p q x hm hn ht,propagator,div_pow,one_pow]
  rw [he]
  exact prop_square_integral _ (mix_mass_pos hm hn ht _)

lemma mass_area (hm : 0 < m) (hn : 0 < n) (d : ℝ) :
    Integrable (fun t => π^2/mixMass m n d t) massMeasure ∧
    (∫ t, π^2/mixMass m n d t ∂massMeasure) = overlap0 m n d := by
  have hi := mass_inverse_continuous hm hn d
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hi
  have hv := mass_inverse_integral hm hn d
  rw [intervalIntegral.integral_of_le zero_le_one] at hv
  have he : (fun t => π^2/mixMass m n d t) = fun t => π^2 * (1/mixMass m n d t) := by
    funext t; ring
  rw [he]
  refine ⟨hi.intervalIntegrable.1.const_mul _,?_⟩
  rw [integral_const_mul,hv,overlap0]
  ring

end
end Stability
