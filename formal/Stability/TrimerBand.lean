import Stability.TrimerRow

/-! Annular restrictions of the trimer row are increasing under set
inclusion after pairing opposite directions. Their convergence to the
full row is uniform in the incoming direction by rotation invariance. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def annulus (L U : ℝ) : Set Momentum := {p | L ≤ ‖p‖ ∧ ‖p‖ ≤ U}

lemma measurable_annulus (L U : ℝ) : MeasurableSet (annulus L U) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

def annRow (a : ℝ) (n : Momentum) (L U : ℝ) :=
  ∫ z in annulus L U, trimerRowDensity a n z

def pairedRow (a : ℝ) (n z : Momentum) :=
  (trimerRowDensity a n z + trimerRowDensity a n (-z))/2

variable {a : ℝ} {n : Momentum}

lemma paired_row_positive (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) (z : Momentum) :
    0 ≤ pairedRow a n z := by
  by_cases h : z = 0
  · simp [h,pairedRow,trimerRowDensity]
  have hp := row_denom_pos ha hb hn z
  have hq := row_denom_pos ha hb hn (-z)
  have hr := norm_pos_iff.mpr h
  unfold pairedRow trimerRowDensity
  rw [norm_neg,inner_neg_right]
  field_simp
  unfold rowDenom
  rw [norm_neg,inner_neg_right]
  nlinarith [mul_nonneg ha.le (sq_nonneg ⟪n,z⟫)]

lemma paired_row_integrable (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) :
    Integrable (pairedRow a n) := by
  have hi := trimer_row_integrable ha hb hn
  exact (hi.add hi.comp_neg).div_const _

lemma ann_row_pair (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) (L U : ℝ) :
    annRow a n L U = ∫ z in annulus L U, pairedRow a n z := by
  have hi := trimer_row_integrable ha hb hn
  have he : (∫ z in annulus L U, trimerRowDensity a n (-z)) = annRow a n L U := by
    unfold annRow
    rw [← integral_indicator (measurable_annulus L U),
      ← integral_indicator (measurable_annulus L U),
      ← integral_neg_eq_self ((annulus L U).indicator (trimerRowDensity a n)) volume]
    congr 1
    funext z
    simp only [Set.indicator,annulus,mem_setOf_eq,norm_neg]
  unfold pairedRow
  rw [integral_div,integral_add hi.integrableOn hi.comp_neg.integrableOn,he]
  unfold annRow
  ring

lemma ann_row_nonneg (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) (L U : ℝ) :
    0 ≤ annRow a n L U := by
  rw [ann_row_pair ha hb hn]
  exact integral_nonneg (paired_row_positive ha hb hn)

lemma ann_row_mono (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1)
    {l u L U : ℝ} (hl : L ≤ l) (hu : u ≤ U) : annRow a n l u ≤ annRow a n L U := by
  simp_rw [ann_row_pair ha hb hn]
  apply setIntegral_mono_set (paired_row_integrable ha hb hn).integrableOn
    (Eventually.of_forall (paired_row_positive ha hb hn))
  exact Eventually.of_forall fun z hz => ⟨hl.trans hz.1,hz.2.trans hu⟩

lemma norm_axis : ‖axis‖ = 1 := by simp [axis]

lemma ann_row_rotation (a : ℝ) (hn : ‖n‖ = 1) (L U : ℝ) :
    annRow a n L U = annRow a axis L U := by
  let R := Submodule.reflection (Submodule.span ℝ ({n-axis} : Set Momentum))ᗮ
  have hr : R n = axis := Submodule.reflection_sub (hn.trans norm_axis.symm)
  unfold annRow
  rw [← integral_indicator (measurable_annulus L U),← integral_indicator (measurable_annulus L U),
    ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      ((annulus L U).indicator (trimerRowDensity a axis))]
  congr 1
  funext z
  simp only [Set.indicator,annulus,mem_setOf_eq,trimerRowDensity,rowDenom,← hr,
    R.inner_map_map,R.norm_map]

lemma ann_row_tendsto (ha : 0 < a) (hb : a < 1) (hn : ‖n‖ = 1) :
    Tendsto (fun M : ℝ => annRow a n M⁻¹ M) atTop
      (𝓝 (2*π^2*√(1-a^2)*angularNorm a)) := by
  rw [← vector_row_identity ha hb hn]
  have hi := trimer_row_integrable ha hb hn
  simp only [annRow,← integral_indicator (measurable_annulus _ _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖trimerRowDensity a n z‖)
  · exact Eventually.of_forall fun M => (hi.indicator (measurable_annulus _ _)).aestronglyMeasurable
  · filter_upwards with M
    filter_upwards with z
    by_cases hz : z ∈ annulus M⁻¹ M
    · simp [hz]
    simp [hz]
  · exact hi.norm
  filter_upwards [momentum_ne_zero] with z hz
  have hl := (tendsto_inv_atTop_zero (𝕜:=ℝ)).eventually (gt_mem_nhds (norm_pos_iff.mpr hz))
  apply tendsto_const_nhds.congr'
  filter_upwards [hl,eventually_ge_atTop ‖z‖] with M hM hM'
  exact (Set.indicator_of_mem (show z ∈ annulus M⁻¹ M from ⟨hM.le,hM'⟩) _).symm

theorem ann_row_witness (ha : 0 < a) (hb : a < 1) (hg : 1 < angularNorm a) :
    ∃ M : ℝ, 1 < M ∧ 2*π^2*√(1-a^2) < annRow a axis M⁻¹ M := by
  have hp : 0 < 1-a^2 := by nlinarith
  have hl := ann_row_tendsto ha hb norm_axis
  have hf := hl.eventually (lt_mem_nhds (show 2*π^2*√(1-a^2) <
      2*π^2*√(1-a^2)*angularNorm a from lt_mul_of_one_lt_right (by positivity) hg))
  exact ((eventually_gt_atTop 1).and hf).exists

end
end Stability
