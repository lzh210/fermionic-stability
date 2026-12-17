import Stability.FormOperator

/-! Characterize the graph using only the initial energy and limits.
The best lower bounds of the form on its core and the operator coincide. -/
open Real Set Filter
open scoped Topology ComplexConjugate ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 680000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : FormCore H) (s : ℝ)

lemma form_min_identity (z : H) (v : FormSpace q) :
    ‖v‖^2-2*(⟪z,formMap q v⟫).re =
      ‖(formMap q).adjoint z-v‖^2-‖(formMap q).adjoint z‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ),ContinuousLinearMap.adjoint_inner_left]
  change ‖v‖^2 - 2*(⟪z,formMap q v⟫).re = ‖(formMap q).adjoint z‖^2 -
    2*(⟪z,formMap q v⟫).re + ‖v‖^2 - ‖(formMap q).adjoint z‖^2
  ring

lemma form_minimizer (z : H) (v : FormSpace q) :
    (∀ r ∈ q.domain, ‖v‖^2 - 2*(⟪z,formMap q v⟫).re ≤ q.value r - 2*(⟪z,r⟫).re) ↔
      v = (formMap q).adjoint z := by
  rw [form_min_identity]
  have he (w : EnergySpace q) :
      q.value (coreInclusion q w)-2*(⟪z,coreInclusion q w⟫).re =
        ‖(formMap q).adjoint z - formLift q w‖^2-‖(formMap q).adjoint z‖^2 := by
    rw [← form_min_identity,form_lift_sq,form_map_lift]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := dense_sequence (form_lift_dense q) ((formMap q).adjoint z)
    have ht := (hu.const_sub ((formMap q).adjoint z)).norm.pow 2
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at ht
    have hh : ‖(formMap q).adjoint z-v‖^2 ≤ 0 := by
      apply ge_of_tendsto' ht
      intro n
      have hh := h _ (core_inclusion_mem q (u n))
      rw [he] at hh
      linarith only [hh]
    have h0 := le_antisymm hh (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  rintro rfl r hr
  obtain ⟨w,rfl⟩ := core_preimage q hr
  rw [he,sub_self,norm_zero]
  exact sub_le_sub_right (by norm_num : (0:ℝ)^2 ≤ ‖(formMap q).adjoint z-formLift q w‖^2) _

theorem form_variational_graph (x y : H) :
    (∃ h : x ∈ (formOperator q s).domain, formOperator q s ⟨x,h⟩ = y) ↔
      ∃ c, FormLimit q x c ∧ ∀ r ∈ q.domain,
        c-2*(⟪y+(s:ℂ) • x,x⟫).re ≤ q.value r-2*(⟪y+(s:ℂ) • x,r⟫).re := by
  rw [form_operator_iff]
  constructor
  · intro h
    let v := (formMap q).adjoint (y+(s:ℂ) • x)
    have hv : formMap q v = x := h
    refine ⟨_,(form_limit_iff q x _).mpr ⟨v,hv,rfl⟩,?_⟩
    have ht := (form_minimizer q (y+(s:ℂ) • x) v).mpr rfl
    rwa [hv] at ht
  rintro ⟨c,hl,ht⟩
  obtain ⟨v,hv,rfl⟩ := (form_limit_iff q x c).mp hl
  have he := (form_minimizer q (y+(s:ℂ) • x) v).mp (by rw [hv]; exact ht)
  rw [he] at hv
  exact hv

def OperatorLower (A : H →ₗ.[ℂ] H) (b : ℝ) : Prop :=
  ∀ x : A.domain, b*‖(x:H)‖^2 ≤ (⟪A x,(x:H)⟫).re

lemma form_operator_lower_domain {b : ℝ} (hb : OperatorLower (formOperator q s) b)
    (z : H) : (b+s)*‖formResolvent q z‖^2 ≤ ‖(formMap q).adjoint z‖^2 := by
  let x : (formOperator q s).domain := ⟨formResolvent q z,⟨z,rfl⟩⟩
  obtain ⟨v,hv,he⟩ := form_operator_pair q s x
  have hh : v = (formMap q).adjoint z := form_map_injective q hv
  rw [hh] at he
  change (b+s)*‖(x:H)‖^2 ≤ _
  linarith only [he,hb x]

theorem form_operator_lower_iff (b : ℝ) :
    OperatorLower (formOperator q s) b ↔ ∀ x ∈ q.domain, (b+s)*‖x‖^2 ≤ q.value x := by
  refine ⟨?_,fun h => form_operator_lower q s h⟩
  intro hb x hx
  obtain ⟨r,rfl⟩ := core_preimage q hx
  obtain ⟨z,hz⟩ := dense_sequence (form_adjoint_dense q) (formLift q r)
  have hv := ((formMap q).continuous.tendsto _).comp hz
  rw [form_map_lift] at hv
  rw [← form_lift_sq]
  exact le_of_tendsto_of_tendsto' ((hv.norm.pow 2).const_mul (b+s)) (hz.norm.pow 2)
    (fun n => form_operator_lower_domain q s hb (z n))

end
end Stability
