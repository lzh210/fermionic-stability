import Stability.TrioOperator
import Stability.CDFComparison

/-! The variational operator for the two-plus-one form in the variables of Correggi, Dell'Antonio, Finco, Michelangeli and Teta. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


def cdfOffset (γ : ℝ) := (100*(|γ/(2*π^2)|+1))^2

def cdfDomainSet (Q : MSPoint) : Set TrioSpace :=
  {x | ∃ ξ, CDFDomain Q (trioWaveOf x) ξ}

open scoped Classical in
def cdfCost (Q : MSPoint) (γ : ℝ) (x : TrioSpace) : ℝ :=
  if h : ∃ ξ, CDFDomain Q (trioWaveOf x) ξ then
    cdfForm Q γ (trioWaveOf x) h.choose + cdfOffset γ*‖x‖^2
  else 0

def CDFCompletion (Q : MSPoint) (γ : ℝ) (x : TrioSpace) (c : ℝ) :=
  ∃ y : ℕ → TrioSpace, (∀ n, y n ∈ cdfDomainSet Q) ∧ Tendsto y atTop (𝓝 x) ∧
    EnergyCauchy (cdfCost Q γ) y ∧ Tendsto (fun n => cdfCost Q γ (y n)) atTop (𝓝 c)

def CDFGraph (Q : MSPoint) (γ : ℝ) (A : TrioOperator) :=
  ∀ x y, (x,y) ∈ A.graph ↔ ∃ c, CDFCompletion Q γ x c ∧
    ∀ v ∈ cdfDomainSet Q, c-2*(⟪y+(cdfOffset γ:ℂ) • x,x⟫).re ≤
      cdfCost Q γ v-2*(⟪y+(cdfOffset γ:ℂ) • x,v⟫).re

theorem cdf_bound_iff (Q : MSPoint) (γ b : ℝ) :
    CDFBound Q γ b ↔ TrioBound (cdfPoint Q) (γ/(2*π^2)) b := by
  constructor
  · intro hb ψ ξ hf h
    have hd := (cdf_domain Q ψ ξ).mpr ⟨Eventually.of_forall hf,h⟩
    rw [← cdf_form_equality _ _ hd]
    exact hb ψ ξ hd
  intro hb ψ ξ hd
  rw [cdf_form_equality _ _ hd]
  exact trio_bound_ae hb hd.fermionic ((cdf_domain _ _ _).mp hd).2

theorem cdf_stable_normal (Q : MSPoint) (γ : ℝ) :
    CDFStable Q γ ↔ TrioStable (cdfPoint Q) (γ/(2*π^2)) :=
  exists_congr (cdf_bound_iff Q γ)

lemma cdf_domain_set_eq (Q : MSPoint) : cdfDomainSet Q = (trioDomain (cdfPoint Q) : Set TrioSpace) := by
  ext x
  change (∃ ξ, CDFDomain Q (trioWaveOf x) ξ) ↔ ∃ ξ, TrioAdmissible _ _ ξ
  exact exists_congr fun ξ => (cdf_domain _ _ _).trans (and_iff_right (trio_wave_fermionic x))

lemma cdf_cost_eq (Q : MSPoint) (γ : ℝ) :
    cdfCost Q γ = trioParticleCost (cdfPoint Q) (γ/(2*π^2)) := by
  classical
  funext x
  by_cases h : ∃ ξ, CDFDomain Q (trioWaveOf x) ξ
  · have hh := h.choose_spec
    rw [cdfCost,dif_pos h,cdf_form_equality Q γ hh,
      trio_particle_value _ ((cdf_domain _ _ _).mp hh).2]
    rfl
  have hn : ¬ ∃ ξ, TrioAdmissible (cdfPoint Q) (trioWaveOf x) ξ := by
    change x ∉ trioDomain (cdfPoint Q)
    exact fun hx => h (show x ∈ cdfDomainSet Q by rw [cdf_domain_set_eq]; exact hx)
  rw [cdfCost,dif_neg h,trioParticleCost,dif_neg hn]

theorem cdf_cost_eval (Q : MSPoint) (γ : ℝ) {x : TrioSpace} {ξ : Vector3}
    (h : CDFDomain Q (trioWaveOf x) ξ) :
    cdfCost Q γ x = cdfForm Q γ (trioWaveOf x) ξ+cdfOffset γ*‖x‖^2 := by
  rw [cdf_cost_eq,cdf_form_equality Q γ h,trio_particle_value _ ((cdf_domain _ _ _).mp h).2]
  rfl

theorem cdf_graph_normal (Q : MSPoint) (γ : ℝ) (A : TrioOperator) :
    CDFGraph Q γ A ↔ TrioFriedrichsGraph (cdfPoint Q) (γ/(2*π^2)) A := by
  unfold CDFGraph CDFCompletion
  rw [cdf_cost_eq,cdf_domain_set_eq]
  rfl

theorem cdf_unique_operator_iff (Q : MSPoint) (γ : ℝ) :
    (∃! A : TrioOperator, CDFGraph Q γ A ∧ IsSelfAdjoint A ∧
      (∀ b, OperatorLower A b ↔ CDFBound Q γ b)) ↔ CDFStable Q γ := by
  rw [cdf_stable_normal]
  constructor
  · rintro ⟨A,ha,_⟩
    exact trio_friedrichs_implies_stable ((cdf_graph_normal Q γ A).mp ha.1)
  intro hs
  refine ⟨trioHamiltonian hs,⟨(cdf_graph_normal _ _ _).mpr (trio_hamiltonian_graph hs),
    trio_hamiltonian_selfadjoint hs,fun b =>
      (trio_hamiltonian_lower_iff hs b).trans (cdf_bound_iff _ _ _).symm⟩,?_⟩
  intro A hA
  exact trio_friedrichs_graph_unique ((cdf_graph_normal _ _ _).mp hA.1)
    (trio_hamiltonian_graph hs)

end
end Stability

