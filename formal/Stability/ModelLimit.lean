import Stability.ModelCauchy

/-! Comparison of the closure in unshifted physical variables with Hilbert space completion. No integrability condition is imposed on a limiting charge. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {D : Type} [MeasureSpace D]

/-- Data verified separately for each of the two source forms. -/
structure SourceCore (F : L D → ℝ → Prop) (S : Submodule ℂ (L D))
    (B : Submodule ℂ S) (q : FormCore S) (b s : ℝ) : Prop where
  pos : 0 < b
  closed : IsClosed (S : Set (L D))
  sector : ∀ x e, F x e → x ∈ S
  cost : ∀ (x : S) e, F x.val e ↔ x ∈ B ∧ q.value x=b*e+s*‖x‖^2
  approx : ApproximatingCore q (B : Set S)

variable {F : L D → ℝ → Prop} {S : Submodule ℂ (L D)} {B : Submodule ℂ S}
    {q : FormCore S} {b s : ℝ} (h : SourceCore F S B q b s)

include h

lemma source_diff_iff {v : ℕ → S} (hm : ∀ n, v n ∈ B)
    (hv : CauchySeq (fun n => (v n).val)) :
    differences F (fun n => (v n).val) ↔ EnergyCauchy q.value v := by
  rw [audit_energy_cauchy q (fun n => h.approx.1 (hm n))]
  apply audit_differences (s:=s) h.pos hv (fun i j => q.value (v i-v j))
  intro i j d
  exact (h.cost (v i-v j) d).trans (and_iff_right (B.sub_mem (hm i) (hm j)))

theorem source_closable : closable F := by
  intro u a ha ht hd
  let v : ℕ → S := fun n => ⟨u n,h.sector _ _ (ha n)⟩
  have hv := fun n => (h.cost (v n) _).mp (ha n)
  have hc := (source_diff_iff h (fun n => (hv n).1) ht.cauchySeq).mp hd
  have ht' : Tendsto v atTop (𝓝 0) := tendsto_subtype_rng.mpr ht
  rw [audit_energy_limit (s:=s) (c:=fun n => q.value (v n)) h.pos ht (fun n => (hv n).2)]
  simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    q.closable v (fun n => h.approx.1 (hv n).1) ht' hc

lemma source_completed_sector {x : L D} {e : ℝ} (hx : completed F x e) : x ∈ S := by
  obtain ⟨_,_,hu,ht,_⟩ := hx
  exact h.closed.mem_of_tendsto ht (Eventually.of_forall fun n => h.sector _ _ (hu n))

lemma source_subset_limit (x : S) (e : ℝ) :
    completed F x.val e ↔ SubsetLimit q (B : Set S) x (b*e+s*‖x‖^2) := by
  constructor
  · rintro ⟨u,a,ha,ht,hd,he⟩
    let v : ℕ → S := fun n => ⟨u n,h.sector _ _ (ha n)⟩
    have hv := fun n => (h.cost (v n) _).mp (ha n)
    exact ⟨v,fun n => (hv n).1,tendsto_subtype_rng.mpr ht,
      (source_diff_iff h (fun n => (hv n).1) ht.cauchySeq).mp hd,
      (audit_energy_limit (s:=s) (c:=fun n => q.value (v n)) h.pos ht
        (fun n => (hv n).2)).mp he⟩
  rintro ⟨v,hv,ht,hc,he⟩
  let a := fun n => (q.value (v n)-s*‖v n‖^2)/b
  have ha (n : ℕ) : q.value (v n)=b*a n+s*‖v n‖^2 := by
    unfold a
    rw [mul_div_cancel₀ _ h.pos.ne',sub_add_cancel]
  have ht' := tendsto_subtype_rng.mp ht
  exact ⟨_,a,fun n => (h.cost (v n) _).mpr ⟨hv n,ha n⟩,ht',
    (source_diff_iff h hv ht'.cauchySeq).mpr hc,
    (audit_energy_limit (s:=s) (c:=fun n => q.value (v n)) h.pos ht' ha).mpr he⟩

variable [CompleteSpace S]

theorem source_form_limit (x : S) (e : ℝ) :
    completed F x.val e ↔ FormLimit q x (b*e+s*‖x‖^2) :=
  (source_subset_limit h x e).trans (subset_limit_iff q _ h.approx _ _)

theorem source_completion (x : L D) (e : ℝ) :
    completed F x e ↔ ∃ v : FormSpace q, (formMap q v).val=x ∧ ‖v‖^2=b*e+s*‖x‖^2 := by
  constructor
  · intro hx
    let y : S := ⟨x,source_completed_sector h hx⟩
    obtain ⟨v,hv,he⟩ := (form_limit_iff q _ _).mp ((source_form_limit h y e).mp hx)
    exact ⟨v,congrArg Subtype.val hv,he⟩
  rintro ⟨v,rfl,he⟩
  exact (source_form_limit h _ _).mpr ((form_limit_iff q _ _).mpr ⟨v,rfl,he⟩)

theorem source_extends {x : L D} {e : ℝ} (hx : F x e) : completed F x e := by
  let y : S := ⟨x,h.sector _ _ hx⟩
  obtain ⟨hy,hz⟩ := (h.cost y _).mp hx
  apply (source_form_limit h y e).mpr
  rw [← hz]
  exact form_limit_extends q (h.approx.1 hy)

theorem source_lower (c : ℝ) : lower (completed F) c ↔ lower F c := by
  refine ⟨fun h' _ _ hf => h' _ _ (source_extends h hf),?_⟩
  rintro h' _ _ ⟨u,a,ha,ht,_,he⟩
  exact le_of_tendsto_of_tendsto' ((ht.norm.pow 2).const_mul c) he fun n => h' _ _ (ha n)

end
end Stability

