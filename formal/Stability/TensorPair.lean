import Stability.TensorSpec
import Stability.FourierForms

/-! Simple tensors as actual products of complex L² functions, with their inner products. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {D : Type} [MeasureSpace D]


lemma tensor_pair_mem (f g : L D) :
    MemLp (fun z : D × D => f z.1 * g z.2) 2 volume := by
  have hm : Measurable (fun z : D × D => f z.1 * g z.2) :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp_rw [norm_mul,mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp g).1).mp (Lp.memLp g))

def tensorPair (f g : L D) : L (D × D) := (tensor_pair_mem f g).toLp _

lemma tensor_pair_ae (f g : L D) :
    tensorPair f g =ᵐ[volume] (fun z => f z.1 * g z.2) :=
  (tensor_pair_mem f g).coeFn_toLp

lemma tensor_pair_eq {f g : L D} {h : L (D × D)} : simpleTensor f g h ↔ h=tensorPair f g := by
  constructor
  · intro hh
    apply Lp.ext
    filter_upwards [hh,tensor_pair_ae f g] with z hz ht
    exact hz.trans ht.symm
  rintro rfl
  exact tensor_pair_ae f g

variable [SigmaFinite (volume : Measure D)]

lemma tensor_pair_inner (f g x y : L D) :
    ⟪tensorPair f g,tensorPair x y⟫ = ⟪f,x⟫*⟪g,y⟫ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_pair_ae f g,tensor_pair_ae x y] with z hz ht
  rw [hz,ht,RCLike.inner_apply,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  ring

lemma tensor_pair_norm (f g : L D) : ‖tensorPair f g‖=‖f‖*‖g‖ := by
  have h := tensor_pair_inner f g f g
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖f‖*‖g‖)).mp
  rw [mul_pow]
  exact_mod_cast h

omit [SigmaFinite (volume : Measure D)] in
lemma tensor_pair_sub_left (f x g : L D) :
    tensorPair (f-x) g=tensorPair f g - tensorPair x g := by
  apply Lp.ext
  filter_upwards [tensor_pair_ae (f-x) g, tensor_pair_ae f g, tensor_pair_ae x g,
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub f x),
    Lp.coeFn_sub (tensorPair f g) (tensorPair x g)] with z ht hf hx hs hu
  rw [ht,hu,Pi.sub_apply,hf,hx,hs,Pi.sub_apply,sub_mul]

omit [SigmaFinite (volume : Measure D)] in
lemma tensor_pair_sub_right (f g y : L D) :
    tensorPair f (g-y)=tensorPair f g - tensorPair f y := by
  apply Lp.ext
  filter_upwards [tensor_pair_ae f (g-y), tensor_pair_ae f g, tensor_pair_ae f y,
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub g y),
    Lp.coeFn_sub (tensorPair f g) (tensorPair f y)] with z ht hg hy hs hu
  rw [ht,hu,Pi.sub_apply,hg,hy,hs,Pi.sub_apply,mul_sub]

lemma tensor_cont_left (g : L D) : Continuous (fun f => tensorPair f g) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← tensor_pair_sub_left,tensor_pair_norm]
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id (x:=𝓝 f))).mul_const ‖g‖)

lemma tensor_cont_right (f : L D) : Continuous (tensorPair f) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← tensor_pair_sub_right,tensor_pair_norm]
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id (x:=𝓝 g))).const_mul ‖f‖)

end
end Stability

