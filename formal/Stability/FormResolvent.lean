import Stability.FormLimit

/-! If J is the completed inclusion, J J* is an injective bounded
self-adjoint operator with dense range. Its inverse, shifted back, is
a partially defined linear map on the original Hilbert space. -/
open Real Set Filter
open scoped Topology ComplexConjugate ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (q : FormCore H)

lemma form_adjoint_dense : DenseRange (formMap q).adjoint := by
  change Dense ((LinearMap.range (formMap q).adjoint : Submodule ℂ (FormSpace q)) : Set (FormSpace q))
  have he : LinearMap.ker (formMap q) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (form_map_injective q)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← ContinuousLinearMap.orthogonal_ker,
    he,Submodule.bot_orthogonal_eq_top]

lemma form_adjoint_injective : Function.Injective (formMap q).adjoint := by
  have hd : Dense ((LinearMap.range (formMap q) : Submodule ℂ H) : Set H) :=
    form_map_dense q
  apply LinearMap.ker_eq_bot.mp
  change LinearMap.ker (formMap q).adjoint = ⊥
  rw [← ContinuousLinearMap.orthogonal_range,← Submodule.orthogonal_closure,
    Submodule.dense_iff_topologicalClosure_eq_top.mp hd,Submodule.top_orthogonal_eq_bot]

def formResolvent : H →L[ℂ] H := (formMap q).comp (formMap q).adjoint

lemma form_resolvent_inj : Function.Injective (formResolvent q) :=
  (form_map_injective q).comp (form_adjoint_injective q)

lemma form_resolvent_dense : DenseRange (formResolvent q) :=
  (form_map_dense q).comp (form_adjoint_dense q) (formMap q).continuous

lemma form_resolvent_symmetric (x y : H) :
    ⟪formResolvent q x,y⟫ = ⟪x,formResolvent q y⟫ := by
  rw [formResolvent,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_left]

lemma form_resolvent_positive (x : H) :
    (⟪x,formResolvent q x⟫).re = ‖(formMap q).adjoint x‖^2 := by
  rw [formResolvent,ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  change ((‖(formMap q).adjoint x‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

def formOperator (s : ℝ) : H →ₗ.[ℂ] H where
  domain := LinearMap.range (formResolvent q).toLinearMap
  toFun := (LinearEquiv.ofInjective (formResolvent q).toLinearMap
    (form_resolvent_inj q)).symm.toLinearMap - (s:ℂ) • (LinearMap.range (formResolvent q).toLinearMap).subtype

lemma form_operator_dense (s : ℝ) : Dense ((formOperator q s).domain : Set H) :=
  form_resolvent_dense q

lemma form_operator_inverse (s : ℝ) (x : (formOperator q s).domain) :
    formResolvent q (formOperator q s x + (s:ℂ) • (x:H)) = (x:H) := by
  change formResolvent q (((LinearEquiv.ofInjective (formResolvent q).toLinearMap
    (form_resolvent_inj q)).symm x - (s:ℂ) • (x:H)) + (s:ℂ) • (x:H)) = (x:H)
  rw [sub_add_cancel]
  exact LinearEquiv.ofInjective_symm_apply (formResolvent q).toLinearMap x

lemma form_operator_iff (s : ℝ) (x y : H) :
    (∃ h : x ∈ (formOperator q s).domain, formOperator q s ⟨x,h⟩ = y) ↔
      formResolvent q (y+(s:ℂ) • x) = x := by
  constructor
  · rintro ⟨h,rfl⟩
    exact form_operator_inverse q s ⟨x,h⟩
  intro he
  have hx : x ∈ (formOperator q s).domain := ⟨_,he⟩
  refine ⟨hx,add_right_cancel (b:=(s:ℂ) • x) ?_⟩
  exact form_resolvent_inj q ((form_operator_inverse q s ⟨x,hx⟩).trans he.symm)

end
end Stability
