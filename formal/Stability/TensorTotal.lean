import Stability.TensorTransform

/-! Totality of products. Testing a wave on every finite rectangle against characters makes the Fourier transform of every rectangular restriction vanish. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {D : Type} [MeasureSpace D] [SigmaFinite (volume : Measure D)]


variable {d : D → D → ℝ}

omit [SigmaFinite (volume : Measure D)] in
lemma wave_test {s : Set D} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    (h : ∀ p, Measurable (fun x => d x p)) (p : D) :
    ∃ f : L D, f =ᵐ[volume] s.indicator (fun x => conj (planeWave (d x p))) := by
  have hm : Measurable (s.indicator (fun x => conj (planeWave (d x p)))) := by
    apply Measurable.indicator _ hs
    have hh := h p
    unfold planeWave
    fun_prop
  have hi : MemLp (s.indicator (fun x => conj (planeWave (d x p)))) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    apply ((integrableOn_const (C:=(1:ℝ)) hfin).integrable_indicator hs).congr
    filter_upwards with x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx,indicator_of_mem hx,Complex.norm_conj,planeWave,
        Complex.norm_exp_ofReal_mul_I,one_pow]
    simp [hx]
  exact ⟨hi.toLp _,hi.coeFn_toLp⟩

lemma tensor_rectangle_zero {n : ℕ} {T : L (D × D) ≃ₗᵢ[ℂ] L (D × D)}
    (ht : unitaryFourier n (doubleDot d) T) (hd : ∀ p, Measurable (fun x => d x p))
    {s t : Set D} (hs : MeasurableSet s) (ht' : MeasurableSet t)
    (hsf : volume s ≠ ⊤) (htf : volume t ≠ ⊤)
    (u : L (D × D)) (h : ∀ f g, ⟪tensorPair f g,u⟫=0) :
    ∀ᵐ z, z ∈ s ×ˢ t → u z=0 := by
  let R := s ×ˢ t
  have hm : MeasurableSet R := hs.prod ht'
  have hf : (volume : Measure (D × D)) R ≠ ⊤ := by
    change (volume.prod volume) (s ×ˢ t) ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hsf htf
  have hmem := (Lp.memLp u).indicator hm
  let v := hmem.toLp _
  have hi : Integrable v := by
    letI : IsFiniteMeasure (volume.restrict R) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
    have hh : IntegrableOn (⇑u) R := ((Lp.memLp u).restrict R).integrable (by norm_num)
    exact (hh.integrable_indicator hm).congr hmem.coeFn_toLp.symm
  have hv : T v = 0 := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    filter_upwards [ht v hi] with p hp
    obtain ⟨f,hf⟩ := wave_test hs hsf hd p.1
    obtain ⟨g,hg⟩ := wave_test ht' htf hd p.2
    change T v p = (0:ℂ)
    have he : (∫ z, planeWave (doubleDot d z p) * v z) = ⟪tensorPair f g,u⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [tensor_pair_ae f g,hmem.coeFn_toLp,
        Measure.quasiMeasurePreserving_fst.ae hf,Measure.quasiMeasurePreserving_snd.ae hg]
        with z hz hx h₁ h₂
      change v z = R.indicator (⇑u) z at hx
      rw [hx,hz,h₁,h₂,RCLike.inner_apply]
      by_cases h₃ : z.1 ∈ s <;> by_cases h₄ : z.2 ∈ t <;>
        simp [R,h₃,h₄,doubleDot,plane_wave_add,mul_comm]
    change T v p = _ * (∫ z, planeWave (doubleDot d z p) * v z) at hp
    rw [hp,he,h,mul_zero]
  have hz : v=0 := T.injective (hv.trans (map_zero T).symm)
  have he : v =ᵐ[volume] (0 : D × D → ℂ) := by rw [hz]; exact Lp.coeFn_zero _ _ _
  filter_upwards [he,hmem.coeFn_toLp] with z hx hy
  intro hr
  rw [indicator_of_mem hr] at hy
  exact hy.symm.trans hx

lemma tensor_total {n : ℕ} {T : L (D × D) ≃ₗᵢ[ℂ] L (D × D)}
    (ht : unitaryFourier n (doubleDot d) T) (hd : ∀ p, Measurable (fun x => d x p))
    (u : L (D × D)) (h : ∀ f g, ⟪tensorPair f g,u⟫=0) : u=0 := by
  have ha : ∀ᵐ z, ∀ i j, z ∈ (spanningSets volume i ×ˢ spanningSets volume j) → u z=0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      tensor_rectangle_zero ht hd (measurableSet_spanningSets _ _) (measurableSet_spanningSets _ _)
        (measure_spanningSets_lt_top _ _).ne (measure_spanningSets_lt_top _ _).ne u h
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [ha] with z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ i, spanningSets volume i by simp)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show z.2 ∈ ⋃ i, spanningSets volume i by simp)
  exact hz i j ⟨hi,hj⟩

end
end Stability

