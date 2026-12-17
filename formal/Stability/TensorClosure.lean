import Stability.TensorAnti

/-! Products of pairs exhaust the two complete target spaces. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {D : Type} [MeasureSpace D]


def pairSet (A : L D → Prop) : Set (L (D × D)) :=
  {z | ∃ x y, A x ∧ A y ∧ z=tensorPair x y}

lemma tensor_span {A : L D → Prop} {B : L (D × D) → Prop}
    (S : Submodule ℂ (L (D × D))) (hs : IsClosed (S : Set (L (D × D))))
    (hb : ∀ x, x ∈ S ↔ B x)
    (hin : ∀ f g, A f → A g → B (tensorPair f g))
    (ht : ∀ u, B u → (∀ f g, A f → A g → ⟪tensorPair f g,u⟫=0) → u=0) :
    closure (Submodule.span ℂ (pairSet A) : Set (L (D × D))) = {z | B z} := by
  let K := Submodule.span ℂ (pairSet A)
  have he : K ≤ S := by
    apply Submodule.span_le.mpr
    rintro z ⟨f,g,hf,hg,rfl⟩
    exact (hb _).mpr (hin f g hf hg)
  have hl : K.topologicalClosure ≤ S := K.topologicalClosure_minimal he hs
  ext u
  change u ∈ K.topologicalClosure ↔ B u
  refine ⟨fun hu => (hb _).mp (hl hu),?_⟩
  intro hu
  obtain ⟨v,hv,w,hw,hw'⟩ := K.topologicalClosure.exists_add_mem_mem_orthogonal u
  have hm : w ∈ S := by
    rw [← show u-v=w by rw [hw']; abel]
    exact S.sub_mem ((hb _).mpr hu) (hl hv)
  have hw0 : w=0 := ht _ ((hb _).mp hm) (fun f g hf hg =>
    hw _ (K.le_topologicalClosure (Submodule.subset_span ⟨f,g,hf,hg,rfl⟩)))
  rw [hw',hw0,add_zero]
  exact hv

lemma tensor_span_all {U : L Z ≃ₗᵢ[ℂ] L Z} (hu : unitaryFourier 6 dot6 U) :
    closure (Submodule.span ℂ (pairSet (D:=Contact.V) fun _ => True) : Set (L Z)) =
    {_z | True} := by
  apply tensor_span ⊤ isClosed_univ (fun _ => iff_of_true (Submodule.mem_top) trivial)
    (fun _ _ _ _ => trivial)
  intro u _ h
  exact tensor_total (d:=fun x y => inner ℝ x y) hu (by intro p; fun_prop) u
    (fun f g => h f g trivial trivial)

lemma tensor_span_sector {T : L X ≃ₗᵢ[ℂ] L X} (ht : unitaryFourier 12 dot12 T) :
    closure (Submodule.span ℂ (pairSet fermion3) : Set (L X)) = {z | fermion4 z} :=
  tensor_span fermionSub fermion_closed mem_fermion_iff (fun _ _ => tensor_in_sector)
    (tensor_anti_total ht)

end
end Stability

