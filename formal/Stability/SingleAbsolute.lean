import Stability.GramSingle
import Stability.LightScale

/-! Absolute integrability for a single exchange. This preliminary
estimate is used before separating the even and odd components. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 550000

variable {c m : ℝ}
def SingleDomain (u : Momentum → ℂ) : Prop :=
  Measurable u ∧ Integrable (fun x => ‖x‖*‖u x‖^2)

lemma single_row_crude {x : Momentum} (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    (hx : x ≠ 0) :
    Integrable (fun y => |singleKernel c m (x,y)| * invSquare y) ∧
    (∫ y, |singleKernel c m (x,y)| * invSquare y) ≤ (1/(1-c)*‖x‖)*invSquare x := by
  have hp := norm_pos_iff.mpr hx
  have ht := sub_pos.mpr hc'
  let L := 1/(2*π^2*(1-c))
  obtain ⟨hi,hv⟩ := resolvent_integral (le_refl 0) hp
  have hle : ∀ᵐ y, ‖|singleKernel c m (x,y)| * invSquare y‖ ≤
      L * resolventProduct 0 ‖x‖ y := by
    filter_upwards [momentum_ne_zero] with y hy
    have hq := norm_pos_iff.mpr hy
    have hs : (1-c)*(‖x‖^2+‖y‖^2) ≤ singleSquare c (x,y)+m :=
      (single_square_lower hc.le (x,y)).trans (le_add_of_nonneg_right hm)
    have hd : 0 < singleSquare c (x,y)+m := lt_of_lt_of_le (by positivity) hs
    rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg
      (single_kernel_nonneg hc.le hc'.le hm _),abs_of_nonneg
      (show 0 ≤ invSquare y by unfold invSquare; positivity)]
    unfold L singleKernel invSquare resolventProduct
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖y‖)]
  have hj : Integrable (fun y => |singleKernel c m (x,y)| * invSquare y) := by
    apply (hi.const_mul _).mono' _ hle
    apply Measurable.aestronglyMeasurable
    unfold singleKernel singleSquare invSquare
    fun_prop
  refine ⟨hj,(integral_mono_ae hj (hi.const_mul _) (hle.mono fun _ h =>
    (le_abs_self _).trans h)).trans ?_⟩
  rw [integral_const_mul,hv]
  unfold L invSquare
  exact le_of_eq (by field_simp; ring)

lemma single_abs_bound (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    {u : Momentum → ℂ} (hu : SingleDomain u) :
    Integrable (kernelForm (singleKernel c m) u) (volume.prod volume) ∧
    (∫ p, ‖kernelForm (singleKernel c m) u p‖ ∂volume.prod volume) ≤
      1/(1-c) * ∫ x, ‖x‖*‖u x‖^2 := by
  have hi : Integrable (fun x => (1/(1-c)*‖x‖)*‖u x‖^2) := by
    simp_rw [mul_assoc]
    exact hu.2.const_mul _
  have h := weighted_schur (by unfold singleKernel singleSquare; fun_prop)
    (single_kernel_symm c m) (by unfold invSquare; fun_prop) hu.1
    (fun _ => by unfold invSquare; positivity)
    (momentum_ne_zero.mono fun _ hx => by unfold invSquare; positivity)
    (momentum_ne_zero.mono fun _ hx => single_row_crude hc hc' hm hx) hi
  simpa only [mul_assoc,integral_const_mul] using h

lemma single_domain_rotate {u : Momentum → ℂ} (hu : SingleDomain u)
    (R : Momentum ≃ₗᵢ[ℝ] Momentum) : SingleDomain (u ∘ R) := by
  have h := (R.measurePreserving.integrable_comp_emb R.toHomeomorph.measurableEmbedding).mpr hu.2
  refine ⟨hu.1.comp R.continuous.measurable,?_⟩
  simpa only [Function.comp_def,R.norm_map] using h

lemma single_domain_add {u v : Momentum → ℂ} (hu : SingleDomain u) (hv : SingleDomain v) :
    SingleDomain (fun x => u x + v x) := by
  have hm := hu.1.add hv.1
  refine ⟨hm,?_⟩
  apply ((hu.2.add hv.2).const_mul (2:ℝ)).mono' (measurable_norm.mul (hm.norm.pow_const _)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x‖*‖u x+v x‖^2)]
  have hh : ‖u x+v x‖^2 ≤ 2*(‖u x‖^2+‖v x‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (v x)) 2,
      sq_nonneg (‖u x‖-‖v x‖)]
  simp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg x)]

lemma single_domain_mul {u : Momentum → ℂ} (hu : SingleDomain u) (a : ℝ) :
    SingleDomain (fun x => a • u x) := by
  have hm := hu.1
  refine ⟨by fun_prop,?_⟩
  apply (hu.2.const_mul (‖a‖^2)).congr
  filter_upwards with x
  rw [norm_smul]
  ring

end
end Stability
