import Stability.Hamiltonian

/-! Positive real changes of units for a self-adjoint form operator, its graph, lower bounds and spectral set. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def changeUnits (A : H →ₗ.[ℂ] H) (b : ℝ) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := ((b⁻¹:ℝ):ℂ) • A.toFun

lemma units_apply (A : H →ₗ.[ℂ] H) (b : ℝ) (x : A.domain) :
    changeUnits A b x = ((b⁻¹:ℝ):ℂ) • A x := rfl

lemma units_graph (A : H →ₗ.[ℂ] H) {b : ℝ} (hb : 0 < b) (x y : H) :
    (x,y) ∈ (changeUnits A b).graph ↔ (x,(b:ℂ) • y) ∈ A.graph := by
  have hp : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [graph_pair,graph_pair]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,by rw [units_apply,Complex.ofReal_inv,smul_inv_smul₀ hp]⟩
  rintro ⟨h,he⟩
  exact ⟨h,by rw [units_apply,he,Complex.ofReal_inv,inv_smul_smul₀ hp]⟩

lemma units_lower_iff (A : H →ₗ.[ℂ] H) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    OperatorLower (changeUnits A b) t ↔ OperatorLower A (b*t) := by
  change (∀ x : A.domain, t*‖(x:H)‖^2 ≤ (⟪changeUnits A b x,(x:H)⟫).re) ↔ _
  unfold OperatorLower
  apply forall_congr'
  intro x
  rw [units_apply,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    le_inv_mul_iff₀ hb,mul_assoc]

variable [CompleteSpace H]

theorem units_form_selfadjoint (q : FormCore H) (s : ℝ) {b : ℝ} (hb : 0 < b) :
    IsSelfAdjoint (changeUnits (formOperator q s) b) := by
  let A := formOperator q s
  let B := changeUnits A b
  have hd : Dense (B.domain : Set H) := form_operator_dense q s
  have hf : B.IsFormalAdjoint B := by
    intro x y
    change ⟪changeUnits A b x,(y:H)⟫ = ⟪(x:H),changeUnits A b y⟫
    rw [units_apply,units_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    exact congrArg (fun z => ((b⁻¹:ℝ):ℂ)*z) (form_operator_symmetric q s x y)
  have hs : B ≤ B.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hf
  change IsSelfAdjoint B
  rw [LinearPMap.isSelfAdjoint_def,eq_comm]
  apply LinearPMap.eq_of_le_of_domain_eq hs
  apply le_antisymm hs.1
  intro x hx
  let y : B.adjoint.domain := ⟨x,hx⟩
  have ht := LinearPMap.adjoint_isFormalAdjoint (T:=B) hd y
  have he (v : A.domain) : ⟪(b:ℂ) • B.adjoint y,(v:H)⟫ = ⟪x,A v⟫ := by
    rw [inner_smul_left,Complex.conj_ofReal,ht v]
    change (b:ℂ)*⟪x,changeUnits A b v⟫ = _
    rw [units_apply,inner_smul_right,← mul_assoc,← Complex.ofReal_mul,
      mul_inv_cancel₀ hb.ne',Complex.ofReal_one,one_mul]
  exact ⟨_,(form_operator_test_iff q s x _).mp he⟩

end
end Stability

