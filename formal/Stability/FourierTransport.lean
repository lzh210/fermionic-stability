import Stability.FourierChart

/-! Existence and uniqueness of the normalized Fourier representation for all four particle and charge spaces. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

variable {D E : Type} [MeasureSpace D] [MeasureSpace E]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {d : D → D → ℝ} {e : E → E → ℝ}


lemma chart_integrable_dense (A : PhysicalChart D ι d) :
    Dense {f : L D | Integrable f} := by
  intro x
  let P := measurePull A.volume_eq
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (integrable_l2_dense (P x))
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => P.symm (v n),?_,?_⟩
  · intro n
    change Integrable (P.symm (v n))
    rw [← measure_pull_integrable A.volume_eq]
    change Integrable (P (P.symm (v n)))
    rw [P.apply_symm_apply]
    exact hv n
  simpa only [Function.comp_def,P.symm_apply_apply] using
    (P.symm.continuous.tendsto (P x)).comp ht

lemma chart_integral (A : PhysicalChart D ι d) (f : L D) (p : D) :
    (∫ x, Complex.exp (↑(-inner ℝ x (A.coords.symm p)) * Complex.I) *
      measurePull A.volume_eq f x) =
     ∫ z, Complex.exp (↑(-d z p) * Complex.I) * f z := by
  rw [← A.volume_eq.integral_comp A.coords.measurableEmbedding
    (fun z => Complex.exp (↑(-d z p) * Complex.I) * f z)]
  apply integral_congr_ae
  filter_upwards [measure_pull_ae A.volume_eq f] with x hx
  rw [hx,← A.pairing,A.coords.apply_symm_apply]

lemma chart_fourier {n : ℕ} (A : PhysicalChart D ι d) (ha : Fintype.card ι=n) :
    ∃! U, unitaryFourier n d U := by
  let P := measurePull A.volume_eq
  obtain ⟨T,ht⟩ := angular_fourier_exists (V:=AxisSpace ι)
  let U := P.trans (T.trans P.symm)
  have hu : unitaryFourier n d U := by
    intro f hf
    have hh := ht (P f) ((measure_pull_integrable A.volume_eq f).mpr hf)
    have hm : Module.finrank ℝ (AxisSpace ι)=n := finrank_euclideanSpace.trans ha
    rw [hm] at hh
    change P.symm (T (P f)) =ᵐ[volume] (fun p => _)
    rw [show P.symm (T (P f)) = _ from measure_pull_symm A.volume_eq (T (P f))]
    filter_upwards [measure_pull_ae A.volume_eq.symm (T (P f)),
      A.volume_eq.symm.quasiMeasurePreserving.ae hh] with p hp h
    rw [hp,h]
    exact congrArg (_ * ·) (chart_integral A f p)
  refine ⟨U,hu,?_⟩
  intro U' h'
  refine DFunLike.ext _ _ (fun f => ?_)
  have hc : IsClosed {g : L D | U' g=U g} := isClosed_eq U'.continuous U.continuous
  refine closure_minimal (s:={g : L D | Integrable g (volume : Measure D)})
    ?_ hc (chart_integrable_dense A f)
  intro g hg
  apply Lp.ext
  filter_upwards [h' g hg,hu g hg] with p hp h
  exact hp.trans h.symm

lemma chart_swap_integral {σ : D ≃ᵐ D} (hs : MeasurePreserving σ)
    (hd : ∀ x y, d (σ x) (σ y)=d x y) (f : L D) (p : D) :
    (∫ x, Complex.exp (↑(-d x p) * Complex.I) * measurePull hs f x) =
      ∫ z, Complex.exp (↑(-d z (σ p)) * Complex.I) * f z := by
  rw [← hs.integral_comp σ.measurableEmbedding
    (fun z => Complex.exp (↑(-d z (σ p)) * Complex.I) * f z)]
  apply integral_congr_ae
  filter_upwards [measure_pull_ae hs f] with x hx
  rw [hx,hd]

lemma chart_swap {n : ℕ} (A : PhysicalChart D ι d) {U : L D ≃ₗᵢ[ℂ] L D}
    (hu : unitaryFourier n d U) {σ : D ≃ᵐ D} (hs : MeasurePreserving σ)
    (hd : ∀ x y, d (σ x) (σ y)=d x y) (f : L D) :
    U (measurePull hs f) = measurePull hs (U f) := by
  have hc : IsClosed {g : L D | U (measurePull hs g)=measurePull hs (U g)} :=
    isClosed_eq (U.continuous.comp (measurePull hs).continuous)
      ((measurePull hs).continuous.comp U.continuous)
  refine closure_minimal (s:={g : L D | Integrable g (volume : Measure D)}) ?_ hc (chart_integrable_dense A f)
  intro g hg
  change U (measurePull hs g)=measurePull hs (U g)
  apply Lp.ext
  filter_upwards [hu _ ((measure_pull_integrable hs g).mpr hg),
    measure_pull_ae hs (U g),hs.quasiMeasurePreserving.ae (hu g hg)] with p hp he ht
  rw [hp,he,ht,chart_swap_integral hs hd]

lemma chart_anti {n : ℕ} (A : PhysicalChart D ι d) {U : L D ≃ₗᵢ[ℂ] L D}
    (hu : unitaryFourier n d U) {σ : D ≃ᵐ D} (hs : MeasurePreserving σ)
    (hd : ∀ x y, d (σ x) (σ y)=d x y) (f : L D) :
    (∀ᵐ x, f (σ x) = -f x) ↔ (∀ᵐ x, U f (σ x) = -U f x) := by
  have ha (g : L D) : (∀ᵐ x, g (σ x) = -g x) ↔ measurePull hs g = -g := by
    have hh := measure_pull_ae hs g
    have hn := Lp.coeFn_neg g
    constructor
    · intro h
      apply Lp.ext
      filter_upwards [hh,hn,h] with x h₁ h₂ h₃
      rw [h₁,h₂,Pi.neg_apply,h₃]
    intro h
    rw [h] at hh
    filter_upwards [hh,hn] with x h₁ h₂
    exact h₁.symm.trans h₂
  rw [ha,ha,← chart_swap A hu hs hd,← map_neg,U.injective.eq_iff]

end
end Stability

