import Stability.TrioClosedEnergy
import Stability.Hamiltonian

/-! The self-adjoint Hamiltonian associated with the form closure.
The graph characterization only uses the original dense domain, its
energies and Cauchy sequences. It also fixes the operator uniquely. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

abbrev TrioOperator := TrioSpace →ₗ.[ℂ] TrioSpace

def TrioFriedrichsGraph (P : LabPoint) (ν : ℝ) (A : TrioOperator) : Prop :=
  ∀ x y : TrioSpace, (x,y) ∈ A.graph ↔
    ∃ c, TrioParticleLimit P ν x c ∧ ∀ r ∈ trioDomain P,
      c-2*(⟪y+(controlShift ν:ℂ) • x,x⟫).re ≤
      trioParticleCost P ν r-2*(⟪y+(controlShift ν:ℂ) • x,r⟫).re

variable {P R : LabPoint} {ν : ℝ} {A B : TrioOperator}

def trioHamiltonian (h : TrioStable P ν) : TrioOperator :=
  formOperator (trioParticleCore h) (controlShift ν)

theorem trio_hamiltonian_graph (h : TrioStable P ν) : TrioFriedrichsGraph P ν (trioHamiltonian h) := by
  intro x y
  rw [graph_pair]
  exact form_variational_graph (trioParticleCore h) (controlShift ν) x y

theorem trio_friedrichs_graph_unique (h : TrioFriedrichsGraph P ν A) (k : TrioFriedrichsGraph P ν B) :
    A = B := by
  apply LinearPMap.eq_of_eq_graph
  apply SetLike.ext
  rintro ⟨x,y⟩
  exact (h x y).trans (k x y).symm

theorem trio_friedrichs_graph_shift (ha : R.a = P.a) (h : TrioFriedrichsGraph P ν A) :
    TrioFriedrichsGraph R ν A := by
  intro x y
  simp only [h x y,trio_particle_limit_shift ha,trio_domain_shift ha,trio_particle_shift ha]

theorem trio_hamiltonian_shift (ha : R.a = P.a) (h : TrioStable P ν) (k : TrioStable R ν) :
    trioHamiltonian k = trioHamiltonian h :=
  trio_friedrichs_graph_unique (trio_hamiltonian_graph k) (trio_friedrichs_graph_shift ha (trio_hamiltonian_graph h))

theorem trio_hamiltonian_selfadjoint (h : TrioStable P ν) : IsSelfAdjoint (trioHamiltonian h) :=
  form_operator_selfadjoint (trioParticleCore h) _

theorem trio_hamiltonian_closed (h : TrioStable P ν) : (trioHamiltonian h).IsClosed :=
  (trio_hamiltonian_selfadjoint h).isClosed

theorem trio_hamiltonian_dense (h : TrioStable P ν) : Dense ((trioHamiltonian h).domain : Set TrioSpace) :=
  (trio_hamiltonian_selfadjoint h).dense_domain

theorem trio_hamiltonian_energy (h : TrioStable P ν) (x : (trioHamiltonian h).domain) :
    TrioClosedEnergy P ν (x:TrioSpace) (⟪trioHamiltonian h x,(x:TrioSpace)⟫).re := by
  obtain ⟨v,hv,he⟩ := form_operator_pair (trioParticleCore h) (controlShift ν) x
  exact (trio_closed_energy_iff h).mpr ⟨v,hv,he.symm⟩

theorem trio_hamiltonian_lower_iff (h : TrioStable P ν) (b : ℝ) :
    OperatorLower (trioHamiltonian h) b ↔ TrioBound P ν b :=
  (form_operator_lower_iff (trioParticleCore h) (controlShift ν) b).trans (trio_particle_bound_iff _ _ _)

theorem trio_hamiltonian_lower (h : TrioStable P ν) :
    OperatorLower (trioHamiltonian h) (-64*(max 0 (-ν))^2) := by
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  have hh := trio_threshold hα P ν
  exact (trio_hamiltonian_lower_iff h _).mpr (hh.2.1 (hh.1.mp h))

theorem trio_hamiltonian_representation (h : TrioStable P ν) (x y : TrioSpace) :
    (x,y) ∈ (trioHamiltonian h).graph ↔
      ∃ v : FormSpace (trioParticleCore h), formMap (trioParticleCore h) v = x ∧
        ∀ w : FormSpace (trioParticleCore h),
          ⟪v,w⟫ - (controlShift ν:ℂ)*⟪x,formMap (trioParticleCore h) w⟫ =
            ⟪y,formMap (trioParticleCore h) w⟫ := by
  rw [graph_pair]
  exact form_representation (trioParticleCore h) _ x y

theorem trio_friedrichs_implies_stable (h : TrioFriedrichsGraph P ν A) : TrioStable P ν := by
  obtain ⟨c,_,hc⟩ := (h 0 0).mp A.graph.zero_mem
  by_contra hs
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  have hh := trio_threshold hα P ν
  have hout := lt_of_not_ge (hh.1.not.mp hs)
  obtain ⟨φ,u,hf,ha,h1,h0⟩ := hh.2.2 hout (c-controlShift ν)
  obtain ⟨x,he⟩ := as_trio (trio_ae hf) ha.measurable ha.finite
  have ht := hc x ⟨u,trio_admissible_wave he ha⟩
  rw [trio_particle_eval ν he ha,trioFormEnergy] at ht
  simp only [smul_zero,add_zero,inner_zero_left,Complex.zero_re,mul_zero,sub_zero,h1,mul_one] at ht
  linarith

end
end Stability
