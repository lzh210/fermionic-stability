import Stability.PositionGraph
import Stability.ModelClosure

/-! Verification of the position-space formulation of the same sharp threshold. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

theorem contact_fourier : Contact.FourierEquivalence := by
  refine ⟨chart_fourier chart12 (by simp [Indices12,Indices6]),
    chart_fourier chart9 (by simp [Indices9,Indices6]),
    chart_fourier chart6 (by simp [Indices6]),
    chart_fourier singleChart (by simp),?_⟩
  intro m μ γ _ _
  constructor
  · intro U C hu _ w
    exact position_equivalent U (position_fermion4 hu) (position_four_iff m μ γ w U C hu)
  intro U C hu _
  exact position_equivalent U (position_fermion3 hu) (position_three_iff m μ γ U C hu)

/-- The mass threshold, graph audit and closure, with unitary equivalence in the variables of both source papers. -/
theorem audited_position :
    ((Contact.WellDefined ∧ Contact.Threshold) ∧ Contact.ClosureAtThreshold) ∧
      Contact.FourierEquivalence :=
  ⟨audited_physical_result,contact_fourier⟩

end
end Stability

