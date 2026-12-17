import Stability.FormLimit

/-! Any subset approximating the initial domain in energy generates exactly the same closed quadratic form. -/
open Real Set Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : FormCore H) (S : Set H)

def ApproximatingCore : Prop :=
  S ⊆ (q.domain : Set H) ∧ ∀ x ∈ q.domain, ∃ y : ℕ → H, (∀ n, y n ∈ S) ∧
    Tendsto (fun n => q.value (y n-x)) atTop (𝓝 0)

def SubsetLimit (x : H) (c : ℝ) : Prop :=
  ∃ y : ℕ → H, (∀ n, y n ∈ S) ∧ Tendsto y atTop (𝓝 x) ∧
    EnergyCauchy q.value y ∧ Tendsto (fun n => q.value (y n)) atTop (𝓝 c)

lemma approx_core_dense (h : ApproximatingCore q S) :
    DenseRange (fun v : {v : EnergySpace q // coreInclusion q v ∈ S} => formLift q v.val) := by
  let V := {v : EnergySpace q // coreInclusion q v ∈ S}
  let f := fun v : V => formLift q v.val
  intro z
  apply (form_lift_dense q).induction_on (p:=fun w => w ∈ closure (range f)) z
    isClosed_closure
  intro x
  obtain ⟨y,hy,ht⟩ := h.2 _ (core_inclusion_mem q x)
  choose u hu using fun n => core_preimage q (x:=y n) (h.1 (hy n))
  let w : ℕ → V := fun n => ⟨u n,(hu n).symm ▸ hy n⟩
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun n => f (w n),fun n => ⟨w n,rfl⟩,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hv := ht.sqrt
  rw [Real.sqrt_zero] at hv
  apply hv.congr
  intro n
  rw [← hu,← form_dist_sq,Real.sqrt_sq dist_nonneg]

theorem subset_limit_iff [CompleteSpace H] (h : ApproximatingCore q S) (x : H) (c : ℝ) :
    SubsetLimit q S x c ↔ FormLimit q x c := by
  constructor
  · rintro ⟨y,hy,ht,hc,he⟩
    exact ⟨y,fun n => h.1 (hy n),ht,hc,he⟩
  intro hx
  obtain ⟨v,rfl,rfl⟩ := (form_limit_iff q x c).mp hx
  obtain ⟨u,hu⟩ := dense_sequence (approx_core_dense q S h) v
  let w := fun n => (u n).val
  obtain ⟨hf,hg⟩ := form_map_limit q (u:=w) hu
  exact ⟨fun n => coreInclusion q (w n),fun n => (u n).property,hf,
    (form_cauchy_iff q w).mp hu.cauchySeq,hg⟩

end
end Stability

