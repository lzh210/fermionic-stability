import Stability.Laboratory

/-! Diagonal and exchange integrability on the initial H^(1/2)
charge domain. All measures are Euclidean Lebesgue measures. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def initialWeight (q : Site) := √(1+‖q.1‖^2+‖q.2.1‖^2+‖q.2.2‖^2)

structure Initial (u : Site → ℂ) : Prop where
  measurable : Measurable u
  finite : Integrable (fun q => initialWeight q*‖u q‖^2)

lemma initial_weight_sq (q : Site) :
    initialWeight q ^ 2 = 1+‖q.1‖^2+‖q.2.1‖^2+‖q.2.2‖^2 :=
  Real.sq_sqrt (by positivity)

lemma initial_weight_lower (q : Site) :
    1 ≤ initialWeight q ∧ ‖q.2.1‖ ≤ initialWeight q ∧ ‖q.2.2‖ ≤ initialWeight q := by
  have h : 0 ≤ initialWeight q := Real.sqrt_nonneg _
  refine ⟨?_,?_,?_⟩ <;> nlinarith [initial_weight_sq q,sq_nonneg ‖q.1‖,
    sq_nonneg ‖q.2.1‖,sq_nonneg ‖q.2.2‖,norm_nonneg q.2.1,norm_nonneg q.2.2]

lemma initial_L2 {u : Site → ℂ} (hu : Initial u) :
    Integrable (fun q => ‖u q‖^2) := by
  have hm := hu.measurable
  apply hu.finite.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with q
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_left (sq_nonneg _) (initial_weight_lower q).1

lemma lab_diag_upper (P : LabPoint) (q : Site) : labD P q ≤ √(1+P.μ)*initialWeight q := by
  have ha := P.pos
  have hb := P.small
  have hc := P.shift
  have hw := (initial_weight_lower q).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [lab_D_sq,mul_pow,Real.sq_sqrt (by positivity),initial_weight_sq]
  have ht : P.a*(1-P.a) ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖q.1‖),
    mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖q.2.2‖),
    mul_nonneg ha.le (sq_nonneg ‖q.2.1‖),
    mul_nonneg hc.le (show 0 ≤ ‖q.1‖^2+‖q.2.1‖^2+‖q.2.2‖^2 by positivity)]

lemma lab_diag_integrable (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Integrable (labDiag P u) := by
  have hm := hu.measurable
  apply (hu.finite.const_mul (√(1+P.μ))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold labDiag labD; fun_prop
  filter_upwards with q
  have := lab_D_positive P q
  unfold labDiag
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ labD P q*‖u q‖^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lab_diag_upper P q) (by positivity)

lemma initial_species {u : Site → ℂ} (hu : Initial u) : Initial (u ∘ siteSpecies) := by
  refine ⟨hu.measurable.comp preserving_site_species.measurable,?_⟩
  apply (preserving_site_species.integrable_comp_of_integrable hu.finite).congr
  filter_upwards with q
  dsimp only [Function.comp_apply,initialWeight,siteSpecies,Prod.swap]
  rw [add_right_comm]

def labBarrier (u : LabCharge) (x : Lab) :=
  ‖u (site x)‖^2*‖x.1.2‖^2*resolventProduct 0 ‖x.1.2‖ x.1.1

lemma barrier_slice (u : Site → ℂ) (q : Site) :
    Integrable (fun p => labBarrier u (labMap (q,p))) ∧
    (∫ p, labBarrier u (labMap (q,p))) = 2*π^2*(‖q.2.1‖*‖u q‖^2) := by
  have he : (fun p => labBarrier u (labMap (q,p))) =
      fun p => ‖u q‖^2*‖q.2.1‖^2*resolventProduct 0 ‖q.2.1‖ p := by
    funext p
    rw [labBarrier,lab_map_site]
    rfl
  rw [he]
  by_cases h : q.2.1 = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  obtain ⟨hi,hg⟩ := resolvent_integral (le_refl (0:ℝ)) hp
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hg,zero_add]
  field_simp

lemma barrier_integrable {u : Site → ℂ} (hu : Initial u) :
    Integrable (labBarrier u) ∧
    (∫ x, labBarrier u x) = 2*π^2*∫ q, ‖q.2.1‖*‖u q‖^2 := by
  have hm := hu.measurable
  have hi : Integrable (fun q => ‖q.2.1‖*‖u q‖^2) := by
    apply hu.finite.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖q.2.1‖*‖u q‖^2)]
    exact mul_le_mul_of_nonneg_right (initial_weight_lower q).2.1 (sq_nonneg _)
  have hh : Integrable (labBarrier u ∘ labMap) (volume.prod volume) := by
    apply prod_nonneg_integrable (f:=fun q p => labBarrier u (labMap (q,p)))
    · have hg : Measurable (labBarrier u) := by
        unfold labBarrier resolventProduct site
        fun_prop
      exact hg.comp labMap.measurable
    · filter_upwards with q
      intro p
      unfold labBarrier resolventProduct
      positivity
    · exact Eventually.of_forall fun q => (barrier_slice u q).1
    simp_rw [fun q => (barrier_slice u q).2]
    exact hi.const_mul _
  refine ⟨(preserving_lab_map.integrable_comp_emb labMap.measurableEmbedding).mp hh,?_⟩
  rw [← preserving_lab_map.integral_comp' (labBarrier u),Measure.volume_eq_prod Site Momentum,
    integral_prod (fun x => labBarrier u (labMap x)) hh]
  simp_rw [fun q => (barrier_slice u q).2]
  rw [integral_const_mul]

end
end Stability
