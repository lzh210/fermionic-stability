import Stability.InternalForm

/-! Fubini reduction of the full charge form. Each exchange is pulled
back through its own volume-preserving map before taking the sum. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 870000

lemma pull_fibers {X Y Z : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {T : X × Y → Z} (ht : MeasurePreserving T volume volume) (he : MeasurableEmbedding T)
    {f : Z → ℝ} (hf : Integrable f) (g : X → Y → ℝ) (hg : ∀ x y, f (T (x,y)) = g x y) :
    (∀ᵐ x, Integrable (g x)) ∧ Integrable (fun x => ∫ y, g x y) ∧
      (∫ z, f z) = ∫ x, ∫ y, g x y := by
  have hh : (f ∘ T) = Function.uncurry g := funext fun p => hg p.1 p.2
  have hi : Integrable (f ∘ T) (volume.prod volume) := ht.integrable_comp_of_integrable hf
  rw [hh] at hi
  refine ⟨hi.prod_right_ae,hi.integral_prod_left,?_⟩
  rw [← ht.integral_comp he f,Measure.volume_eq_prod]
  exact (integral_congr_ae (f:=fun p => f (T p)) (g:=Function.uncurry g)
    (μ:=volume.prod volume) (Eventually.of_forall fun p => hg p.1 p.2)).trans (integral_prod _ hi)

lemma integral_form_sum {X : Type*} [MeasureSpace X] {f g h k : X → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) (hk : Integrable k) :
    (∫ x, f x) + (∫ x, g x) + (∫ x, h x) - (∫ x, k x) =
      ∫ x, f x + g x + h x - k x := by
  rw [integral_sub (f:=fun x => f x+g x+h x) ((hf.add hg).add hh) hk,
    integral_add (f:=fun x => f x+g x) (hf.add hg) hh,integral_add hf hg]

variable {u : Site → ℂ}

lemma center_diagonal_integral (P : LabPoint) (hu : Initial u) :
    (∀ᵐ K, Integrable (internalDiagonal (1-P.a) (centerShift P K) (centerCharge P.a u K))) ∧
    Integrable (fun K => ∫ q, internalDiagonal (1-P.a) (centerShift P K) (centerCharge P.a u K) q) ∧
    (∫ q, labDiag P u q) = ∫ K, ∫ q, internalDiagonal (1-P.a) (centerShift P K) (centerCharge P.a u K) q := by
  apply pull_fibers (preserving_center_site P.a) (centerSite P.a).measurableEmbedding
    (lab_diag_integrable P hu) (fun K => internalDiagonal (1-P.a) (centerShift P K) (centerCharge P.a u K))
  rintro K ⟨p,k⟩
  rw [labDiag,center_D]
  rfl

lemma center_norm_integral (a : ℝ) (hu : Initial u) :
    Integrable (fun K => massNorm (centerCharge a u K)) ∧
    massNorm u = ∫ K, massNorm (centerCharge a u K) :=
  (pull_fibers (preserving_center_site a) (centerSite a).measurableEmbedding (initial_L2 hu)
    (fun K q => ‖centerCharge a u K q‖^2) (fun _ _ => rfl)).2

theorem center_form_integral (P : LabPoint) (hu : Initial u) :
    Integrable (fun K => internalForm P.a (centerShift P K) (centerCharge P.a u K)) ∧
    labT P u = ∫ K, internalForm P.a (centerShift P K) (centerCharge P.a u K) := by
  obtain ⟨_,hi,hD⟩ := center_diagonal_integral P hu
  obtain ⟨_,hh,hH⟩ := pull_fibers (preserving_center_lab P.a) (centerLab P.a).measurableEmbedding
    (lab_entry_integrable (lab_heavy_integrable P hu))
    (fun K => singleJoint P.a (centerShift P K) (centerCharge P.a u K ∘ Prod.swap))
    (center_single_joint P u)
  obtain ⟨_,hl,hL⟩ := pull_fibers
    (preserving_species.comp (preserving_center_lab (reciprocal P).a))
    ((involution_embedding preserving_species.measurable (fun _ => rfl)).comp
      (centerLab (reciprocal P).a).measurableEmbedding)
    (lab_entry_integrable (lab_light_integrable P hu))
    (fun K => singleJoint (1-P.a) (centerShift P K) (centerCharge P.a u K))
    (center_light_joint P u)
  obtain ⟨_,hd,hB⟩ := pull_fibers (preserving_center_lab P.a) (centerLab P.a).measurableEmbedding
    (lab_entry_integrable (lab_double_integrable P hu))
    (fun K => doubleJoint P.a (centerShift P K) (centerCharge P.a u K))
    (center_double_joint P u)
  refine ⟨((hi.add hh).add hl).sub hd,?_⟩
  rw [lab_expanded_T P hu,hD,hH,hL,hB]
  exact integral_form_sum hi hh hl hd

lemma center_charge_measurable {u : Site → ℂ} (hu : Measurable u)
    (a : ℝ) (K : Momentum) : Measurable (centerCharge a u K) :=
  hu.comp ((centerSite a).measurable.comp (measurable_const.prodMk measurable_id))

theorem charge_lower_from_internal (P : LabPoint) (h : InternalLower P.a) : ChargeLower P := by
  intro u hu
  obtain ⟨hi,hv⟩ := center_norm_integral P.a hu
  obtain ⟨hj,hw⟩ := center_form_integral P hu
  rw [hv,hw,← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) hj
  filter_upwards [(center_diagonal_integral P hu).1] with K hK
  apply le_trans _ (h (centerShift P K) (center_shift_pos P K) _ (center_charge_measurable hu.measurable _ _) hK)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (center_shift_ge P K)) (by norm_num))
    (integral_nonneg fun _ => sq_nonneg _)

end
end Stability
