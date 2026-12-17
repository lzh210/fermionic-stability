import Stability.ModelWellDefined
import Stability.ModelOperator
import Stability.MSCompletion
import Stability.CDFOperator

/-! The original particle energies have the asserted closed semibounded realizations throughout the closed stability region. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {Q R : MSPoint} {γ : ℝ}

theorem contact_four_core (h : MSStable Q γ) (w : Regularity) :
    SourceCore (form4 w Q.m Q.μ γ) fermionSub (originalFourDomain Q w)
      (particleCore (ms_normal_stable h)) (msB Q) (controlShift (msCoupling Q γ)) := by
  have hw := ms_weighted_core (contact_weight w)
  exact ⟨ms_B_pos Q,fermion_closed,fun _ _ => audit_four_in_sector Q,contact_cost_four Q w γ,
    ms_approx_core (ms_normal_stable h) hw.cut hw.basic⟩

theorem contact_three_core (h : CDFStable Q γ) :
    SourceCore (form3 Q.m Q.μ γ) trioSub (trioDomain (cdfPoint Q))
      (trioParticleCore ((cdf_stable_normal Q γ).mp h)) 1 (controlShift (γ/(2*π^2))) := by
  refine ⟨one_pos,trio_sub_closed,fun _ _ => audit_three_in_sector Q,contact_cost_three Q γ,
    Subset.rfl,?_⟩
  intro x hx
  refine ⟨fun _ => x,fun _ => hx,?_⟩
  simp only [sub_self,core_zero]
  exact tendsto_const_nhds

theorem contact_four_closure (h : MSStable Q γ) (w : Regularity) :
    closureLaw (form4 w Q.m Q.μ γ) fermion4 :=
  source_closure_law (contact_four_core h w) mem_fermion_iff (contact_proper_four Q w γ)

theorem contact_three_closure (h : CDFStable Q γ) :
    closureLaw (form3 Q.m Q.μ γ) fermion3 :=
  source_closure_law (contact_three_core h) mem_trio_iff (contact_proper_three Q γ)

theorem contact_completed_four (h : MSStable Q γ) (w v : Regularity) :
    completed (form4 w Q.m Q.μ γ) = completed (form4 v Q.m Q.μ γ) := by
  funext x e
  exact propext ((source_completion (contact_four_core h w) x e).trans
    (source_completion (contact_four_core h v) x e).symm)

theorem contact_completed_shift (h : MSStable Q γ) (hm : R.m=Q.m) (w v : Regularity) :
    completed (form4 w Q.m Q.μ γ) = completed (form4 v R.m R.μ γ) := by
  have he := contact_four_shift Q R hm γ
  have hr : MSStable R γ := (contact_stable_four R γ .isotropic).mp
    (he ▸ (contact_stable_four Q γ .isotropic).mpr h)
  rw [contact_completed_four h w .isotropic,he,contact_completed_four hr .isotropic v]

theorem contact_closure : Contact.ClosureAtThreshold := by
  intro m μ s γ hm hμ hs
  let Q : MSPoint := ⟨m,μ,hm,hμ⟩
  let R : MSPoint := ⟨m,s,hm,hs⟩
  constructor
  · exact fun h => contact_three_closure (Q:=Q) (γ:=γ) ((contact_stable_three Q γ).mp h)
  intro w h
  have hk := (contact_stable_four Q γ w).mp h
  exact ⟨contact_four_closure (Q:=Q) (γ:=γ) hk w,
    contact_completed_shift (Q:=Q) (R:=R) (γ:=γ) hk rfl w⟩

theorem audited_physical_result :
    (Contact.WellDefined ∧ Contact.Threshold) ∧ Contact.ClosureAtThreshold :=
  ⟨audited_threshold,contact_closure⟩

end
end Stability

