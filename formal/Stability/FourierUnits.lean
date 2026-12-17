import Stability.FourierPlancherel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Change from the frequency convention with character exp(−2πi·) to the unitary angular momentum convention exp(−i·). The Jacobian is part of the isometry. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate FourierTransform
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]


open Module

variable {c : ℝ}

def changeVariable (f : L V) (c : ℝ) (x : V) : ℂ :=
  (√(c^finrank ℝ V) : ℂ)*f (c • x)

lemma variable_norm (f : L V) (hc : 0 < c) (x : V) :
    ‖changeVariable f c x‖^2 = c^finrank ℝ V * ‖f (c • x)‖^2 := by
  rw [changeVariable,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (by positivity)]

lemma variable_mem (f : L V) (hc : 0 < c) : MemLp (changeVariable f c) 2 volume := by
  have hm : Measurable (changeVariable f c) :=
    measurable_const.mul ((Lp.stronglyMeasurable f).measurable.comp (measurable_const_smul c))
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp_rw [variable_norm f hc]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)
  exact ((integrable_comp_smul_iff volume _ hc.ne').mpr hi).const_mul _

def variableLp (hc : 0 < c) (f : L V) : L V := (variable_mem f hc).toLp _

lemma variable_lp_ae (hc : 0 < c) (f : L V) :
    variableLp hc f =ᵐ[volume] changeVariable f c := (variable_mem f hc).coeFn_toLp

lemma transform_norm_sq (f : L V) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma variable_isometry (hc : 0 < c) (f : L V) : ‖variableLp hc f‖=‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [transform_norm_sq,transform_norm_sq]
  calc
    _ = ∫ x, c^finrank ℝ V * ‖f (c • x)‖^2 := by
      apply integral_congr_ae
      filter_upwards [variable_lp_ae hc f] with x hx
      rw [hx,variable_norm f hc]
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
        (fun y => ‖f y‖^2) c (hR:=hc.le),smul_eq_mul,← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hc.ne'),one_mul]

lemma variable_inverse (hc : 0 < c) (f : L V) :
    variableLp hc (variableLp (inv_pos.mpr hc) f) = f := by
  apply Lp.ext
  filter_upwards [variable_lp_ae hc (variableLp (inv_pos.mpr hc) f),
    (Measure.quasiMeasurePreserving_smul volume hc.ne').ae (variable_lp_ae (inv_pos.mpr hc) f)]
    with x hx hy
  change variableLp (inv_pos.mpr hc) f (c • x) = changeVariable f c⁻¹ (c • x) at hy
  rw [hx,changeVariable,hy,changeVariable,inv_smul_smul₀ hc.ne',inv_pow,Real.sqrt_inv,
    Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast
      (sqrt_pos_of_pos (pow_pos hc (finrank ℝ V))).ne'),one_mul]

def frequencyDilation (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hc : 0 < c) :
    L V ≃ₗᵢ[ℂ] L V := by
  let A : L V →ₗᵢ[ℂ] L V := {
    toFun := variableLp hc
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [variable_lp_ae hc (f+g),Lp.coeFn_add (variableLp hc f) (variableLp hc g),
        variable_lp_ae hc f,variable_lp_ae hc g,
        (Measure.quasiMeasurePreserving_smul volume hc.ne').ae (Lp.coeFn_add f g)] with x h h' u v j
      change (f+g : L V) (c • x) = _ at j
      simp only [h,h',Pi.add_apply,u,v,changeVariable,j,mul_add]
    map_smul' := by
      intro z f
      apply Lp.ext
      filter_upwards [variable_lp_ae hc (z • f),Lp.coeFn_smul z (variableLp hc f),
        variable_lp_ae hc f,
        (Measure.quasiMeasurePreserving_smul volume hc.ne').ae (Lp.coeFn_smul z f)] with x h h' u j
      change (z • f : L V) (c • x) = _ at j
      simp only [h,h',Pi.smul_apply,u,changeVariable,j,smul_eq_mul,RingHom.id_apply,mul_left_comm]
    norm_map' := variable_isometry hc }
  exact LinearIsometryEquiv.ofSurjective A fun f => ⟨_,variable_inverse hc f⟩

theorem angular_fourier_exists :
    ∃ U : L V ≃ₗᵢ[ℂ] L V, ∀ f : L V, Integrable f →
      ∀ᵐ p : V, U f p = (√(((2*π)⁻¹)^finrank ℝ V) : ℂ) *
        ∫ x, Complex.exp ((↑(-inner ℝ x p) : ℂ) * Complex.I) * f x := by
  have hc : 0 < (2*π)⁻¹ := by positivity
  obtain ⟨U,hU⟩ := unitary_l2_fourier (V:=V)
  refine ⟨U.trans (frequencyDilation V hc),?_⟩
  intro f hf
  filter_upwards [variable_lp_ae hc (U f),
    (Measure.quasiMeasurePreserving_smul volume hc.ne').ae (hU _ hf)] with p hp ht
  change U f ((2*π)⁻¹ • p) = 𝓕 f ((2*π)⁻¹ • p) at ht
  change variableLp hc (U f) p = _
  rw [hp,changeVariable,ht,Real.fourierIntegral_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,real_inner_smul_right,neg_mul,← mul_assoc,neg_mul,mul_inv_cancel₀ (by positivity),
    neg_mul,one_mul]

end
end Stability

