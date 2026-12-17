import Stability.ClipMoment

/-! Feynman representation of the finite directional moment. The
cutoff is removed on both sides by dominated convergence. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 660000

variable {m n : ℝ}

lemma mix_point_neg (p q : Momentum) (t : ℝ) : mixPoint (-p) (-q) t = -mixPoint p q t := by
  unfold mixPoint; module

lemma clipped_feynman (N : ℕ) (a p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    (∫ x, clipped N a x * propOdd p q m n x) =
      ∫ z, shiftedClip N a p q z * massKernel m n ‖p-q‖ z ∂massMeasure.prod volume := by
  obtain ⟨hi,hi',he⟩ := prop_moment_bounded p q hm hn (clip_meas N a) (clip_bound N a)
  obtain ⟨hj,hj',hf⟩ := prop_moment_bounded (-p) (-q) hm hn (clip_meas N a) (clip_bound N a)
  simp only [mix_point_neg,← sub_eq_add_neg,neg_sub_neg,norm_sub_rev q p] at hj' hf
  simp only [propOdd,shiftedClip,mul_div_assoc',div_mul_eq_mul_div,mul_sub,sub_mul]
  rw [integral_div,integral_div,integral_sub hi hj,integral_sub hi' hj',he,hf]

lemma mix_direction_bound (a p q : Momentum) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |⟪a,mixPoint p q t⟫| ≤ |⟪a,p⟫| + |⟪a,q⟫| := by
  rw [mixPoint,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht.1,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ht.2)
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1))

lemma shifted_moment_limit (a p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun N => ∫ z, shiftedClip N a p q z * massKernel m n ‖p-q‖ z ∂massMeasure.prod volume)
      atTop (𝓝 (∫ z, ⟪a,mixPoint p q z.1⟫ * massKernel m n ‖p-q‖ z ∂massMeasure.prod volume)) := by
  have hi := (mass_kernel_integrable hm hn ‖p-q‖).norm.const_mul (|⟪a,p⟫| + |⟪a,q⟫|)
  apply tendsto_integral_of_dominated_convergence _ _ hi
  · intro N
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae mass_parameter_range] with z hz
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (shifted_clip_bound N a p q hz) (norm_nonneg _)
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [shifted_clip_eventual a p q z] with N hN
    rw [hN]
  intro N
  have := clip_meas N a
  apply Measurable.aestronglyMeasurable
  unfold shiftedClip mixPoint massKernel propagator propDen mixMass massPoly
  fun_prop

theorem directional_parameter (a p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    (∫ x, ⟪a,x⟫ * propOdd p q m n x) =
      ∫ t, ⟪a,mixPoint p q t⟫*(π^2/mixMass m n ‖p-q‖ t) ∂massMeasure := by
  have hl := clipped_moment_limit a p q hm hn
  simp_rw [clipped_feynman _ a p q hm hn] at hl
  rw [tendsto_nhds_unique hl (shifted_moment_limit a p q hm hn)]
  have hh : Measurable (fun z : ℝ × Momentum => ⟪a,mixPoint p q z.1⟫) := by
    unfold mixPoint; fun_prop
  have hi := (mass_kernel_integrable hm hn ‖p-q‖).bdd_mul'
    hh.aestronglyMeasurable (c:=|⟪a,p⟫| + |⟪a,q⟫|) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae mass_parameter_range] with z hz
      rw [Real.norm_eq_abs]
      exact mix_direction_bound a p q hz)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [mass_parameter_range] with t ht
  rw [integral_const_mul,(mass_kernel_slice hm hn ‖p-q‖ ht).2]

end
end Stability
