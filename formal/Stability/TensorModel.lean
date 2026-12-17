import Stability.TensorWeights
import Stability.TensorClosure

/-! Identification by simple products and the density of their linear span. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {D : Type} [MeasureSpace D] [SigmaFinite (volume : Measure D)]


variable {U : L D ≃ₗᵢ[ℂ] L D} {T : L (D × D) ≃ₗᵢ[ℂ] L (D × D)}
    {w : D → ℝ} {W : D × D → ℝ} {A : L D → Prop} {B : L (D × D) → Prop}

omit [SigmaFinite (volume : Measure D)] in
lemma tensor_bessel (hw : 0 ≤ w) (hW : ∀ z, W z = w z.1 * w z.2)
    (hf : ∀ x y, T (tensorPair x y)=tensorPair (U x) (U y))
    {f g x y : L D} (hx : bessel U w f x) (hy : bessel U w g y) :
    bessel T W (tensorPair f g) (tensorPair x y) := by
  unfold bessel
  rw [hf]
  filter_upwards [tensor_pair_ae x y,tensor_pair_ae (U f) (U g),
    Measure.quasiMeasurePreserving_fst.ae hx,Measure.quasiMeasurePreserving_snd.ae hy]
    with z hz ht h₁ h₂
  rw [hz,ht,hW,Real.sqrt_mul (hw _),Complex.ofReal_mul,h₁,h₂]
  ring

omit [SigmaFinite (volume : Measure D)] in
lemma tensor_image (hw : 0 ≤ w) (hW : ∀ z, W z = w z.1 * w z.2)
    (hf : ∀ x y, T (tensorPair x y)=tensorPair (U x) (U y)) (hc : coordinates U w A) :
    {z | ∃ f g h x y, A f ∧ A g ∧ bessel U w f x ∧ bessel U w g y ∧
      simpleTensor f g h ∧ bessel T W h z} = pairSet A := by
  ext z
  constructor
  · rintro ⟨f,g,h,x,y,ha,hb,hx,hy,hh,hz⟩
    rw [tensor_pair_eq] at hh
    rw [hh] at hz
    exact ⟨x,y,((hc.2.2.1 f x hx).1).mp ha,((hc.2.2.1 g y hy).1).mp hb,
      bessel_single hz (tensor_bessel hw hW hf hx hy)⟩
  rintro ⟨x,y,ha,hb,rfl⟩
  obtain ⟨f,hx,_⟩ := hc.2.1 x
  obtain ⟨g,hy,_⟩ := hc.2.1 y
  exact ⟨f,g,_,x,y,((hc.2.2.1 f x hx).1).mpr ha,((hc.2.2.1 g y hy).1).mpr hb,
    hx,hy,tensor_pair_ae f g,tensor_bessel hw hW hf hx hy⟩

theorem tensor_model (hw : 0 ≤ w) (hW : ∀ z, W z = w z.1 * w z.2)
    (hf : ∀ x y, T (tensorPair x y)=tensorPair (U x) (U y))
    (hc : coordinates U w A) (ht : coordinates T W B)
    (hd : closure (Submodule.span ℂ (pairSet A) : Set (L (D × D))) = {z | B z}) :
    tensorSpace U T w W A B := by
  refine ⟨hc,ht,fun f g => ⟨_,tensor_pair_ae f g,fun _ h => tensor_pair_eq.mp h⟩,?_,?_,?_⟩
  · intro f g h x y z hh hx hy hz
    rw [tensor_pair_eq.mp hh,tensor_pair_eq.mp hz]
    exact tensor_bessel hw hW hf hx hy
  · intro f g x y h v hh hv
    rw [tensor_pair_eq.mp hh,tensor_pair_eq.mp hv,tensor_pair_inner]
  rw [tensor_image hw hW hf hc]
  exact hd

end
end Stability

