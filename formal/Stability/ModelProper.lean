import Stability.PhysicalAudit
import Stability.ModelThreshold
import Stability.TrioValue

/-! Quadratic graphs on dense subspaces of particle L². The criteria here do not assume semiboundedness. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {D : Type} [MeasureSpace D]

lemma audit_energy_parallelogram {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {C : H → ℝ} {x y : H}
    (h : C (x+((-1:ℝ):ℂ) • y) =
      (1-(-1:ℝ))*C x + (-1:ℝ)*C (x+y)+((-1:ℝ)^2-(-1:ℝ))*C y)
    (s : ℝ) :
    (C (x+y)-s*‖x+y‖^2)+(C (x-y)-s*‖x-y‖^2) =
      2*((C x-s*‖x‖^2)+(C y-s*‖y‖^2)) := by
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,← sub_eq_add_neg] at h
  linarith only [h,congrArg (fun t : ℝ => s*t) (parallelogram_law_with_norm ℂ x y)]

lemma audit_proper {F : L D → ℝ → Prop} {A : L D → Prop}
    (S : Submodule ℂ (L D)) (B : Submodule ℂ S)
    (C : S → ℝ) (b s : ℝ) (hb : 0 < b)
    (hS : ∀ ψ, ψ ∈ S ↔ A ψ) (hclosed : IsClosed (S : Set (L D)))
    (ha : ∀ ψ e, F ψ e → ψ ∈ S) (hunit : ∃ ψ, ‖ψ‖=1 ∧ A ψ)
    (hd : Dense (B : Set S))
    (he : ∀ (x : S) e, F x.val e ↔ x ∈ B ∧ C x=b*e+s*‖x‖^2)
    (hs : ∀ x ∈ B, ∀ z : ℂ, C (z • x)=‖z‖^2*C x)
    (hl : ∀ x ∈ B, ∀ y ∈ B, ∀ t : ℝ, C (x+(t:ℂ) • y) =
      (1-t)*C x+t*C (x+y)+(t^2-t)*C y) :
    properForm F A := by
  have avail (x : S) (hx : x ∈ B) : ∃ e, F x.val e :=
    ⟨(C x-s*‖x‖^2)/b,(he x _).mpr ⟨hx,by field_simp; ring⟩⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext ψ
    rw [mem_setOf_eq,← hS]
    constructor
    · exact fun h => closure_minimal (s:={ψ | ∃ e, F ψ e})
        (fun x ⟨e,hf⟩ => ha _ e hf) hclosed h
    intro h
    let x : S := ⟨ψ,h⟩
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
    exact mem_closure_iff_seq_limit.mpr ⟨fun n => (u n).val,fun n => avail _ (hu n),
      (continuous_subtype_val.tendsto x).comp ht⟩
  · obtain ⟨ψ,hψ,hf⟩ := hunit
    let x : S := ⟨ψ,(hS _).mpr hf⟩
    have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖x‖=1 from hψ]; norm_num)
    obtain ⟨y,hy,hn⟩ := hd.exists_mem_open (isOpen_ne_fun continuous_id
      (continuous_const (y:=(0:S)))) ⟨x,hx⟩
    have hp : y ≠ 0 := hn
    let z := (‖y‖ : ℂ)⁻¹
    obtain ⟨e,hv⟩ := avail _ (B.smul_mem z hy)
    exact ⟨_,e,show ‖z • y‖=1 from norm_smul_inv_norm (𝕜:=ℂ) hp,hv⟩
  · intro ψ e f h k
    let x : S := ⟨ψ,ha _ _ h⟩
    exact mul_left_cancel₀ hb.ne' (add_right_cancel
      (((he x _).mp h).2.symm.trans ((he x _).mp k).2))
  · intro ψ e h z
    let x : S := ⟨ψ,ha _ _ h⟩
    obtain ⟨hx,hv⟩ := (he x _).mp h
    refine (he (z • x) _).mpr ⟨B.smul_mem _ hx,?_⟩
    rw [hs _ hx,hv,norm_smul]
    ring
  intro ψ φ e f h k
  let x : S := ⟨ψ,ha _ _ h⟩
  let y : S := ⟨φ,ha _ _ k⟩
  obtain ⟨hx,hv⟩ := (he x _).mp h
  obtain ⟨hy,hw⟩ := (he y _).mp k
  obtain ⟨p,hp⟩ := avail _ (B.add_mem hx hy)
  obtain ⟨q,hq⟩ := avail _ (B.sub_mem hx hy)
  refine ⟨p,q,hp,hq,mul_left_cancel₀ hb.ne' ?_⟩
  have hh := audit_energy_parallelogram (hl _ hx _ hy (-1)) s
  rw [hv,hw,((he _ _).mp hp).2,((he _ _).mp hq).2] at hh
  linarith only [hh]

end
end Stability

