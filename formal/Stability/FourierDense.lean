import Stability.PhysicalModel
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Plancherel's identity on Schwartz functions and density of their L² classes. The Fourier convention in this module is the Mathlib character with 2π. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate FourierTransform ContDiff
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]


def schwartzInto (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    SchwartzMap V ℂ →L[ℂ] L V := SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma schwartz_into_ae (g : SchwartzMap V ℂ) : schwartzInto V g =ᵐ[volume] g :=
  g.coeFn_toLp 2 volume

lemma schwartz_test (g : SchwartzMap V ℂ) (f : L V) :
    ⟪schwartzInto V g,f⟫ = ∫ x, f x*conj (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [schwartz_into_ae g] with x hx
  rw [hx,RCLike.inner_apply]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma smooth_test (g : V → ℝ) (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ h : SchwartzMap V ℂ, ∀ x, h x = g x :=
  ⟨(hc.comp_left (g:=Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd),fun _ => rfl⟩

theorem schwartz_into_dense : DenseRange (schwartzInto V) := by
  let T := (schwartzInto V).toLinearMap
  change Dense (LinearMap.range T : Set (L V))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff,
    Submodule.orthogonal_closure,eq_bot_iff]
  intro f hf
  change f=0
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp f).locallyIntegrable (by norm_num))
  intro g hd hc
  obtain ⟨h,hh⟩ := smooth_test g hd hc
  have hz : ⟪schwartzInto V h,f⟫=0 := hf _ ⟨h,rfl⟩
  rw [schwartz_test] at hz
  simp_rw [hh,Complex.conj_ofReal,mul_comm] at hz
  simpa only [Complex.real_smul] using hz

lemma fourier_conj_inv (f : V → ℂ) (y : V) :
    𝓕 (fun x => conj (f x)) y = conj (𝓕⁻ f y) := by
  rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,smul_eq_mul,map_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp only [neg_mul,Complex.ofReal_neg,mul_neg]

lemma fourier_adjoint_l1 {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ y, 𝓕 f y * conj (g y)) = ∫ x, f x * conj (𝓕⁻ g x) := by
  have hc : Integrable (fun x => conj (g x)) := by
    refine hg.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hg.1) ?_
    filter_upwards with x
    simp
  have hh : (innerₗ V).flip = innerₗ V := by
    ext x y
    exact real_inner_comm _ _
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ V)
    Real.continuous_fourierChar continuous_inner hf hc
  rw [hh] at h
  simp_rw [← fourier_conj_inv]
  exact h

theorem schwartz_plancherel (f g : SchwartzMap V ℂ) :
    ⟪schwartzInto V (SchwartzMap.fourierTransformCLE ℂ g),
      schwartzInto V (SchwartzMap.fourierTransformCLE ℂ f)⟫ =
    ⟪schwartzInto V g,schwartzInto V f⟫ := by
  let G := SchwartzMap.fourierTransformCLE ℂ g
  rw [schwartz_test,schwartz_test]
  calc
    _ = ∫ y, 𝓕 f y * conj (G y) := by
      apply integral_congr_ae
      filter_upwards [schwartz_into_ae (SchwartzMap.fourierTransformCLE ℂ f)] with y hy
      rw [hy]
      rfl
    _ = ∫ x, f x * conj (𝓕⁻ G x) := fourier_adjoint_l1 f.integrable G.integrable
    _ = _ := by
      have he : 𝓕⁻ G = g := by
        rw [← SchwartzMap.fourierTransformCLE_symm_apply ℂ]
        exact congrArg (fun h : SchwartzMap V ℂ => (h : V → ℂ))
          ((SchwartzMap.fourierTransformCLE ℂ).symm_apply_apply g)
      rw [he]
      apply integral_congr_ae
      filter_upwards [schwartz_into_ae f] with x hx
      rw [hx]

end
end Stability

