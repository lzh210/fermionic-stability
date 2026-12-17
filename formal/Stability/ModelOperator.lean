import Stability.ModelComplete
import Stability.Units

/-! The graph of the self-adjoint operator from the closed source energy. The finite-difference identity tests every complex direction of the completed domain. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {D : Type} [MeasureSpace D] {F : L D → ℝ → Prop}
    {S : Submodule ℂ (L D)} [CompleteSpace S] {B : Submodule ℂ S}
    {q : FormCore S} {b s : ℝ} (h : SourceCore F S B q b s)

omit [CompleteSpace S] in
lemma source_pair_algebra (v w : FormSpace q) (x y r : S) {c e : ℝ}
    (hc : ‖v‖^2=b*c+s*‖x‖^2) (he : ‖w‖^2=b*e+s*‖r‖^2) :
    ‖v+w‖^2=b*(c+e+2*(⟪y,r⟫).re)+s*‖x+r‖^2 ↔
      (⟪v,w⟫).re=(⟪(b:ℂ) • y+(s:ℂ) • x,r⟫).re := by
  rw [norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),inner_add_left,inner_smul_left,
    inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,hc,he]
  simp only [show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl]
  constructor <;> intro h <;> linarith only [h]

lemma source_real_ext {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v w : V) (h : ∀ z : V, (⟪v,z⟫).re=(⟪w,z⟫).re) : v=w := by
  have he : (⟪v-w,v-w⟫).re = 0 := by rw [inner_sub_left,Complex.sub_re,h,sub_self]
  rw [inner_self_eq_norm_sq_to_K] at he
  change ((‖v-w‖:ℂ)^2).re = 0 at he
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

include h

lemma source_pair (v w : FormSpace q) (y : S) {c e : ℝ}
    (hc : completed F (sourceMap q v) c) (he : completed F (sourceMap q w) e) :
    completed F (sourceMap q v + sourceMap q w) (c+e+2*(⟪y.val,sourceMap q w⟫).re) ↔
      (⟪v,w⟫).re=(⟪(b:ℂ) • y+(s:ℂ) • formMap q v,formMap q w⟫).re := by
  have hh := source_pair_algebra v w (formMap q v) y (formMap q w)
    (b:=b) (s:=s) ((source_image h _ _).mp hc) ((source_image h _ _).mp he)
  rw [← map_add,source_image h,map_add]
  exact hh

theorem source_operator_graph (x y : S) :
    (x,y) ∈ (changeUnits (formOperator q s) b).graph ↔ associated F x.val y.val := by
  rw [units_graph _ h.pos,graph_pair,form_operator_iff]
  constructor
  · intro hx
    let v := (formMap q).adjoint ((b:ℂ) • y+(s:ℂ) • x)
    have hv : formMap q v = x := hx
    obtain ⟨c,hc⟩ := source_image_exists h v
    have hf : sourceMap q v = x.val := congrArg Subtype.val hv
    refine ⟨c,hf ▸ hc,?_⟩
    intro r e he
    obtain ⟨w,hw,_⟩ := (source_completion h r e).mp he
    change sourceMap q w = r at hw
    rw [← hf,← hw]
    rw [← hw] at he
    apply (source_pair h v w y hc he).mpr
    rw [hv]
    exact congrArg Complex.re ((formMap q).adjoint_inner_left _ _)
  rintro ⟨c,hc,ht⟩
  obtain ⟨v,hv,_⟩ := (source_completion h x.val c).mp hc
  have h₁ : formMap q v = x := Subtype.ext hv
  change sourceMap q v = x.val at hv
  rw [← hv] at hc ht
  have hk : v=(formMap q).adjoint ((b:ℂ) • y+(s:ℂ) • x) := by
    apply source_real_ext
    intro w
    obtain ⟨e,he⟩ := source_image_exists h w
    have hm := (source_pair h v w y hc he).mp (ht _ e he)
    rw [h₁] at hm
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hm
  exact (congrArg (formMap q) hk).symm.trans h₁


theorem source_operator_bounds (t : ℝ) :
    lower F t ↔ OperatorLower (changeUnits (formOperator q s) b) t := by
  rw [units_lower_iff _ h.pos,form_operator_lower_iff]
  constructor
  · intro ht x hx
    let e := (q.value x-s*‖x‖^2)/b
    have he : q.value x=b*e+s*‖x‖^2 := by
      unfold e
      rw [mul_div_cancel₀ _ h.pos.ne',sub_add_cancel]
    have hf : completed F x.val e := (source_form_limit h _ _).mpr
      (he ▸ form_limit_extends q hx)
    have hg : t*‖x‖^2 ≤ e := (source_lower h t).mpr ht _ _ hf
    rw [he,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hg h.pos.le) le_rfl
  intro ht x e hf
  let v : S := ⟨x,h.sector x e hf⟩
  obtain ⟨hv,he⟩ := (h.cost v _).mp hf
  have hg := ht v (h.approx.1 hv)
  rw [he,add_mul,mul_assoc] at hg
  exact le_of_mul_le_mul_left (le_of_add_le_add_right hg) h.pos

theorem source_operator_value (x : (changeUnits (formOperator q s) b).domain) :
    completed F (x:S).val (⟪changeUnits (formOperator q s) b x,(x:S)⟫).re := by
  obtain ⟨v,hv,he⟩ := form_operator_pair q s x
  apply (source_form_limit h _ _).mpr
  apply (form_limit_iff q _ _).mpr
  refine ⟨v,hv,?_⟩
  rw [units_apply,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,he,
    ← mul_assoc,mul_inv_cancel₀ h.pos.ne',one_mul,sub_add_cancel]

theorem source_realization : ∃! H : S →ₗ.[ℂ] S, realizes F S H := by
  have hs := units_form_selfadjoint q s h.pos
  refine ⟨_,⟨hs,hs.isClosed,hs.dense_domain,source_operator_graph h,
    source_operator_value h,source_operator_bounds h⟩,?_⟩
  intro H hH
  apply LinearPMap.eq_of_eq_graph
  apply SetLike.ext
  rintro ⟨x,y⟩
  exact (hH.2.2.2.1 x y).trans (source_operator_graph h x y).symm

theorem source_closure_law {A : L D → Prop} (ha : ∀ x, x ∈ S ↔ A x)
    (hi : properForm F A) : closureLaw F A :=
  ⟨source_closable h,source_proper h ha hi,source_form_complete h,
    fun _ _ => source_extends h,source_completed_idem h,source_lower h,
    S,inferInstance,ha,source_realization h⟩


end
end Stability

