import Stability.PositionAudit
import Stability.TensorModel

/-! The two Hilbert tensor product interpretations of (2.2) and their exact physical momentum weights. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {D : Type} [MeasureSpace D]


lemma full_coordinates {w : D → ℝ} (U : L D ≃ₗᵢ[ℂ] L D) (hw : Measurable w)
    (h : ∀ p, 1 ≤ w p) : coordinates U w (fun _ => True) :=
  bessel_coordinates hw h (fun _ _ _ => Iff.rfl) ⊤ isClosed_univ
    (fun _ => iff_of_true Submodule.mem_top trivial)

lemma pair_coordinates {w : Z → ℝ} {U : L Z ≃ₗᵢ[ℂ] L Z} (hu : unitaryFourier 6 dot6 U)
    (hw : Measurable w) (h : ∀ p, 1 ≤ w p) (he : ∀ z, w z.swap=w z) :
    coordinates U w fermion3 := by
  refine bessel_coordinates hw h ?_ trioSub trio_sub_closed mem_trio_iff
  intro f x hx
  exact (position_fermion3 hu f).trans (bessel_anti h hx Prod.swap trio_preserving he)

lemma pair_sector_tensor {w : Z → ℝ} {W : X → ℝ} {U : L Z ≃ₗᵢ[ℂ] L Z}
    {T : L X ≃ₗᵢ[ℂ] L X} (hu : unitaryFourier 6 dot6 U) (ht : unitaryFourier 12 dot12 T)
    (hw : Measurable w) (h : ∀ p, 1 ≤ w p) (he : ∀ z, w z.swap=w z)
    (hW : ∀ z, W z = w z.1*w z.2) :
    tensorSpace U T w W fermion3 fermion4 := by
  have hm : Measurable W := by
    rw [show W = _ from funext hW]
    exact (hw.comp measurable_fst).mul (hw.comp measurable_snd)
  have hp (p : X) : 1 ≤ W p := hW p ▸ one_le_mul_of_one_le_of_one_le (h p.1) (h p.2)
  have hc : coordinates T W fermion4 := by
    refine bessel_coordinates hm hp ?_ fermionSub fermion_closed mem_fermion_iff
    intro f x hx
    rw [position_fermion4 ht]
    apply and_congr
    · apply bessel_anti hp hx heavySwap preserving_heavy
      intro p
      rw [hW,hW]
      exact congrArg (· * w p.2) (he p.1)
    apply bessel_anti hp hx lightSwap preserving_light
    intro p
    rw [hW,hW]
    exact congrArg (w p.1 * ·) (he p.2)
  exact tensor_model (fun p => zero_le_one.trans (h p)) hW (tensor_fourier chart6 hu ht)
    (pair_coordinates hu hw h he) hc (tensor_span_sector ht)

theorem contact_tensors : Contact.TensorEquivalence := by
  intro C U T hc hu ht
  have hm : Measurable oneWeight := by unfold oneWeight; fun_prop
  have h (p) : 1 ≤ oneWeight p := le_add_of_nonneg_right (sq_nonneg _)
  have hb : Measurable bothWeight := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have h' (z) : 1 ≤ bothWeight z := one_le_mul_of_one_le_of_one_le (h _) (h _)
  refine ⟨tensor_model (fun p => zero_le_one.trans (h p)) (fun _ => rfl)
    (tensor_fourier singleChart hc hu) (full_coordinates C hm h) (full_coordinates U hb h')
    (tensor_span_all hu),?_,?_⟩
  · exact pair_sector_tensor hu ht (by unfold twoWeight; fun_prop)
      (fun p => (le_add_of_nonneg_right (sq_nonneg _)).trans
        (le_add_of_nonneg_right (sq_nonneg _)))
      (fun z => by simp only [twoWeight,Prod.fst_swap,Prod.snd_swap]; ring) (fun _ => rfl)
  exact pair_sector_tensor hu ht hb h' (fun z => mul_comm _ _) (fun z => by
    rcases z with ⟨⟨p,q⟩,k,l⟩
    simp only [Contact.weight,bothWeight,oneWeight,mul_assoc])

theorem audited_source_model :
    (((Contact.WellDefined ∧ Contact.Threshold) ∧ Contact.ClosureAtThreshold) ∧
      Contact.FourierEquivalence) ∧ Contact.TensorEquivalence :=
  ⟨audited_position,contact_tensors⟩

end
end Stability

