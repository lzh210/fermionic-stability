import Stability.FormResolvent

/-! The closed form gives a self-adjoint operator on H. Both directions
of the graph characterization and equality of adjoint domains are included. -/
open Real Set Filter
open scoped Topology ComplexConjugate ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (q : FormCore H) (s : ℝ)

omit [CompleteSpace H] in
lemma shift_inner_iff (x y v w : H) :
    ⟪y+(s:ℂ) • x,v⟫ = ⟪x,w+(s:ℂ) • v⟫ ↔ ⟪y,v⟫ = ⟪x,w⟫ := by
  rw [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    add_left_inj]

theorem form_operator_test_iff (x y : H) :
    (∀ v : (formOperator q s).domain, ⟪y,(v:H)⟫ = ⟪x,formOperator q s v⟫) ↔
      formResolvent q (y+(s:ℂ) • x) = x := by
  constructor
  · intro h
    apply ext_inner_right ℂ
    intro z
    let v : (formOperator q s).domain := ⟨formResolvent q z,⟨z,rfl⟩⟩
    have he : formOperator q s v + (s:ℂ) • (v:H) = z :=
      form_resolvent_inj q (form_operator_inverse q s v)
    have hu := (shift_inner_iff s x y (v:H) (formOperator q s v)).mpr (h v)
    rw [he] at hu
    rw [form_resolvent_symmetric]
    exact hu
  intro he v
  apply (shift_inner_iff s x y _ _).mp
  have ht := form_resolvent_symmetric q (y+(s:ℂ) • x) (formOperator q s v+(s:ℂ) • (v:H))
  rw [form_operator_inverse,he] at ht
  exact ht.symm

theorem form_operator_symmetric : (formOperator q s).IsFormalAdjoint (formOperator q s) :=
  fun x => (form_operator_test_iff q s x _).mpr (form_operator_inverse q s x)

theorem form_operator_selfadjoint : IsSelfAdjoint (formOperator q s) := by
  have hd := form_operator_dense q s
  have hs : formOperator q s ≤ (formOperator q s).adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint hd (form_operator_symmetric q s)
  rw [LinearPMap.isSelfAdjoint_def,eq_comm]
  apply LinearPMap.eq_of_le_of_domain_eq hs
  apply le_antisymm hs.1
  intro x hx
  let y : (formOperator q s).adjoint.domain := ⟨x,hx⟩
  have ht := LinearPMap.adjoint_isFormalAdjoint (T:=formOperator q s) hd y
  have he := (form_operator_test_iff q s x _).mp ht
  exact ⟨_,he⟩

theorem form_operator_closed : (formOperator q s).IsClosed :=
  (form_operator_selfadjoint q s).isClosed

/-- The full weak equation characterizes the operator graph. -/
theorem form_representation (x y : H) :
    (∃ h : x ∈ (formOperator q s).domain, formOperator q s ⟨x,h⟩ = y) ↔
      ∃ v : FormSpace q, formMap q v = x ∧
        ∀ w : FormSpace q, ⟪v,w⟫ - (s:ℂ)*⟪x,formMap q w⟫ = ⟪y,formMap q w⟫ := by
  rw [form_operator_iff]
  have equivalence (v : FormSpace q) :
      (∀ w : FormSpace q, ⟪v,w⟫ - (s:ℂ)*⟪x,formMap q w⟫ = ⟪y,formMap q w⟫) ↔
        v = (formMap q).adjoint (y+(s:ℂ) • x) := by
    constructor
    · intro h
      apply ext_inner_right ℂ
      intro w
      rw [ContinuousLinearMap.adjoint_inner_left,inner_add_left,inner_smul_left,Complex.conj_ofReal]
      exact sub_eq_iff_eq_add.mp (h w)
    rintro rfl w
    rw [ContinuousLinearMap.adjoint_inner_left,inner_add_left,inner_smul_left,
      Complex.conj_ofReal,add_sub_cancel_right]
  simp_rw [equivalence]
  constructor
  · intro he
    exact ⟨_,he,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact hv

lemma form_operator_pair (x : (formOperator q s).domain) :
    ∃ v : FormSpace q, formMap q v = (x:H) ∧
      (⟪formOperator q s x,(x:H)⟫).re = ‖v‖^2 - s*‖(x:H)‖^2 := by
  obtain ⟨v,hv,hw⟩ := (form_representation q s x (formOperator q s x)).mp ⟨x.property,rfl⟩
  refine ⟨v,hv,?_⟩
  have he := hw v
  rw [hv,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  change (‖v‖:ℂ)^2 - (s:ℂ)*(‖(x:H)‖:ℂ)^2 = _ at he
  rw [← he,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re]

theorem form_operator_lower {b : ℝ} (hb : ∀ y ∈ q.domain, (b+s)*‖y‖^2 ≤ q.value y)
    (x : (formOperator q s).domain) :
    b*‖(x:H)‖^2 ≤ (⟪formOperator q s x,(x:H)⟫).re := by
  obtain ⟨v,hv,he⟩ := form_operator_pair q s x
  have hh := form_map_lower q hb v
  rw [hv] at hh
  linarith

end
end Stability
