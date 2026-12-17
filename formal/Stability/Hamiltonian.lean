import Stability.ClosedEnergy

/-! The self-adjoint Hamiltonian associated with the form closure.
The graph characterization only uses the original dense domain, its
energies and Cauchy sequences. It also fixes the operator uniquely. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

abbrev ParticleOperator := FermionSpace →ₗ.[ℂ] FermionSpace

def FriedrichsGraph (P : LabPoint) (ν : ℝ) (A : ParticleOperator) : Prop :=
  ∀ x y : FermionSpace, (x,y) ∈ A.graph ↔
    ∃ c, ParticleLimit P ν x c ∧ ∀ r ∈ fermionDomain P,
      c-2*(⟪y+(controlShift ν:ℂ) • x,x⟫).re ≤
      particleCost P ν r-2*(⟪y+(controlShift ν:ℂ) • x,r⟫).re

variable {P R : LabPoint} {ν : ℝ} {A B : ParticleOperator}

def hamiltonian (h : Stable P ν) : ParticleOperator :=
  formOperator (particleCore h) (controlShift ν)

lemma graph_pair {H : Type*} [AddCommGroup H] [Module ℂ H] (T : H →ₗ.[ℂ] H) (x y : H) :
    (x,y) ∈ T.graph ↔ ∃ h : x ∈ T.domain, T ⟨x,h⟩ = y := by
  rw [LinearPMap.mem_graph_iff]
  change (∃ z : T.domain, (z:H) = x ∧ T z = y) ↔ _
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨z.property,rfl⟩
  rintro ⟨h,rfl⟩
  exact ⟨⟨x,h⟩,rfl,rfl⟩

theorem hamiltonian_graph (h : Stable P ν) : FriedrichsGraph P ν (hamiltonian h) := by
  intro x y
  rw [graph_pair]
  exact form_variational_graph (particleCore h) (controlShift ν) x y

theorem friedrichs_graph_unique (h : FriedrichsGraph P ν A) (k : FriedrichsGraph P ν B) :
    A = B := by
  apply LinearPMap.eq_of_eq_graph
  apply SetLike.ext
  rintro ⟨x,y⟩
  exact (h x y).trans (k x y).symm

theorem friedrichs_graph_shift (ha : R.a = P.a) (h : FriedrichsGraph P ν A) :
    FriedrichsGraph R ν A := by
  intro x y
  simp only [h x y,particle_limit_shift ha,fermion_domain_shift ha,particle_shift ha]

theorem hamiltonian_shift (ha : R.a = P.a) (h : Stable P ν) (k : Stable R ν) :
    hamiltonian k = hamiltonian h :=
  friedrichs_graph_unique (hamiltonian_graph k) (friedrichs_graph_shift ha (hamiltonian_graph h))

theorem hamiltonian_selfadjoint (h : Stable P ν) : IsSelfAdjoint (hamiltonian h) :=
  form_operator_selfadjoint (particleCore h) _

theorem hamiltonian_closed (h : Stable P ν) : (hamiltonian h).IsClosed :=
  (hamiltonian_selfadjoint h).isClosed

theorem hamiltonian_dense (h : Stable P ν) : Dense ((hamiltonian h).domain : Set FermionSpace) :=
  (hamiltonian_selfadjoint h).dense_domain

theorem hamiltonian_energy (h : Stable P ν) (x : (hamiltonian h).domain) :
    ClosedEnergy P ν (x:FermionSpace) (⟪hamiltonian h x,(x:FermionSpace)⟫).re := by
  obtain ⟨v,hv,he⟩ := form_operator_pair (particleCore h) (controlShift ν) x
  exact (closed_energy_iff h).mpr ⟨v,hv,he.symm⟩

theorem hamiltonian_lower_iff (h : Stable P ν) (b : ℝ) :
    OperatorLower (hamiltonian h) b ↔ BoundAt P ν b :=
  (form_operator_lower_iff (particleCore h) (controlShift ν) b).trans (particle_bound_iff _ _ _)

theorem hamiltonian_lower (h : Stable P ν) :
    OperatorLower (hamiltonian h) (-2500*(max 0 (-ν))^2) := by
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  have hh := sharp_threshold hα P ν
  exact (hamiltonian_lower_iff h _).mpr (hh.2.1 (hh.1.mp h))

theorem hamiltonian_representation (h : Stable P ν) (x y : FermionSpace) :
    (x,y) ∈ (hamiltonian h).graph ↔
      ∃ v : FormSpace (particleCore h), formMap (particleCore h) v = x ∧
        ∀ w : FormSpace (particleCore h),
          ⟪v,w⟫ - (controlShift ν:ℂ)*⟪x,formMap (particleCore h) w⟫ =
            ⟪y,formMap (particleCore h) w⟫ := by
  rw [graph_pair]
  exact form_representation (particleCore h) _ x y

theorem friedrichs_implies_stable (h : FriedrichsGraph P ν A) : Stable P ν := by
  obtain ⟨c,_,hc⟩ := (h 0 0).mp A.graph.zero_mem
  by_contra hs
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  have hh := sharp_threshold hα P ν
  have hout := hh.1.not.mp hs
  obtain ⟨φ,u,hf,ha,h1,h0⟩ := hh.2.2 hout (c-controlShift ν)
  obtain ⟨x,he⟩ := as_fermion (fermionic_ae hf) ha.measurable ha.finite
  have ht := hc x ⟨u,admissible_wave he ha⟩
  rw [particle_eval ν he ha,formEnergy] at ht
  simp only [smul_zero,add_zero,inner_zero_left,Complex.zero_re,mul_zero,sub_zero,h1,mul_one] at ht
  linarith

end
end Stability
