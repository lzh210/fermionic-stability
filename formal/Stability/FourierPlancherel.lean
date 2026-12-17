import Stability.FourierDense
import Mathlib.Analysis.Normed.Operator.Completeness

/-! The Fourier transform extends to a surjective complex isometry of the particle space. Its formula agrees with the integral for every L¹ ∩ L² vector. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate FourierTransform
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]


lemma unitary_from_dense {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] [AddCommGroup G] [Module ℂ G]
    (i : G →ₗ[ℂ] H) (hi : Function.Injective i) (hd : DenseRange i)
    (u : G ≃ₗ[ℂ] G) (hn : ∀ x, ‖i (u x)‖=‖i x‖) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x, U (i x)=i (u x) := by
  let S := LinearMap.range i
  let j : G ≃ₗ[ℂ] S := LinearEquiv.ofInjective i hi
  let f := (i.comp u.toLinearMap).comp j.symm.toLinearMap
  have h₁ (x : G) : f (j x)=i (u x) := by simp [f]
  have h₂ (x : S) : ‖f x‖=‖x‖ := by
    obtain ⟨x,rfl⟩ := j.surjective x
    rw [h₁,hn]
    rfl
  let F : S →ₗᵢ[ℂ] H := ⟨f,h₂⟩
  have ds : DenseRange S.subtypeL := by
    intro x
    exact closure_mono (s:=range i) (t:=range S.subtypeL) (fun _ ⟨a,ha⟩ => ⟨j a,ha⟩) (hd x)
  have he : IsUniformInducing S.subtypeL := isometry_subtype_coe.isUniformInducing
  let T := F.toContinuousLinearMap.extend S.subtypeL ds he
  have ht (x : G) : T (i x)=i (u x) := by
    exact (F.toContinuousLinearMap.extend_eq S.subtypeL ds he (j x)).trans (h₁ x)
  have hp (x : H) : ‖T x‖=‖x‖ := by
    apply hd.induction_on (p:=fun y => ‖T y‖=‖y‖) x
      (isClosed_eq T.continuous.norm continuous_norm)
    intro a
    rw [ht,hn]
  let A : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,hp⟩
  have ha : Function.Surjective A := by
    intro x
    apply hd.induction_on (p:=fun z => z ∈ range A) x A.isometry.isClosedEmbedding.isClosed_range
    intro y
    obtain ⟨z,rfl⟩ := u.surjective y
    exact ⟨i z,ht z⟩
  exact ⟨LinearIsometryEquiv.ofSurjective A ha,ht⟩

theorem unitary_schwartz :
    ∃ U : L V ≃ₗᵢ[ℂ] L V, ∀ f : SchwartzMap V ℂ,
      U (schwartzInto V f) = schwartzInto V (SchwartzMap.fourierTransformCLE ℂ f) := by
  apply unitary_from_dense (schwartzInto V).toLinearMap (SchwartzMap.injective_toLp 2 volume)
    schwartz_into_dense (SchwartzMap.fourierTransformCLE ℂ).toLinearEquiv
  intro f
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact congrArg RCLike.re (schwartz_plancherel f f)


theorem unitary_l2_fourier :
    ∃ U : L V ≃ₗᵢ[ℂ] L V, ∀ f : L V, Integrable f → U f =ᵐ[volume] 𝓕 f := by
  obtain ⟨U,hU⟩ := unitary_schwartz (V:=V)
  refine ⟨U,?_⟩
  intro f hf
  have ht : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous (L:=innerₗ V)
    Real.continuous_fourierChar continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) ht.locallyIntegrable
  intro g hd hc
  obtain ⟨h,hh⟩ := smooth_test g hd hc
  let A : SchwartzMap V ℂ ≃L[ℂ] SchwartzMap V ℂ := SchwartzMap.fourierTransformCLE ℂ
  have he : U (schwartzInto V (A.symm h)) = schwartzInto V h := by
    rw [hU]
    exact congrArg (schwartzInto V) (A.apply_symm_apply h)
  have hk : ⟪schwartzInto V h,U f⟫ = ⟪schwartzInto V (A.symm h),f⟫ := by
    rw [← he,U.inner_map_map]
  rw [schwartz_test,schwartz_test] at hk
  have hi : (A.symm h : V → ℂ) = 𝓕⁻ h := SchwartzMap.fourierTransformCLE_symm_apply ℂ h
  rw [hi,← fourier_adjoint_l1 hf h.integrable] at hk
  simp_rw [hh,Complex.conj_ofReal,mul_comm] at hk
  simpa only [Complex.real_smul] using hk

lemma integrable_l2_dense : Dense {f : L V | Integrable f} := by
  apply (show Dense (range (schwartzInto V)) from schwartz_into_dense).mono
  rintro _ ⟨f,rfl⟩
  exact f.integrable.congr (schwartz_into_ae f).symm


end
end Stability

