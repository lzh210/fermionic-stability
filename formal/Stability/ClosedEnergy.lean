import Stability.FermionValue
import Stability.FormVariational

/-! The closed four-particle form as a relation on physical waves and
energies. This definition refers only to the initial form and convergence.
The Hilbert space construction proves completeness and uniqueness. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

def ParticleLimit (P : LabPoint) (ν : ℝ) (x : FermionSpace) (c : ℝ) : Prop :=
  ∃ u : ℕ → FermionSpace, (∀ n, u n ∈ fermionDomain P) ∧ Tendsto u atTop (𝓝 x) ∧
    EnergyCauchy (particleCost P ν) u ∧ Tendsto (fun n => particleCost P ν (u n)) atTop (𝓝 c)

def ClosedEnergy (P : LabPoint) (ν : ℝ) (x : FermionSpace) (E : ℝ) : Prop :=
  ParticleLimit P ν x (E + controlShift ν * ‖x‖^2)

variable {P R : LabPoint} {ν : ℝ} {x : FermionSpace} {c d : ℝ}

lemma particle_limit_shift (ha : R.a = P.a) (ν : ℝ) (x : FermionSpace) (c : ℝ) :
    ParticleLimit R ν x c ↔ ParticleLimit P ν x c := by
  rw [ParticleLimit,ParticleLimit,fermion_domain_shift ha,
    show particleCost R ν = particleCost P ν from funext (particle_shift ha ν)]

theorem closed_energy_shift (ha : R.a = P.a) (ν : ℝ) (x : FermionSpace) (c : ℝ) :
    ClosedEnergy R ν x c ↔ ClosedEnergy P ν x c := particle_limit_shift ha ν x _

theorem closed_energy_iff (h : Stable P ν) :
    ClosedEnergy P ν x c ↔ ∃ v : FormSpace (particleCore h),
      formMap (particleCore h) v = x ∧ ‖v‖^2 - controlShift ν * ‖x‖^2 = c := by
  change FormLimit (particleCore h) x (c+controlShift ν*‖x‖^2) ↔ _
  rw [form_limit_iff]
  simp only [sub_eq_iff_eq_add]

theorem closed_energy_single (h : Stable P ν) (hc : ClosedEnergy P ν x c)
    (hd : ClosedEnergy P ν x d) : c = d :=
  add_right_cancel (form_limit_unique (particleCore h) hc hd)

theorem closed_energy_initial (h : Stable P ν) {φ : Wave} {u : LabCharge}
    (he : waveOf x =ᵐ[volume] φ) (ha : Admissible P φ u) :
    ClosedEnergy P ν x (fullForm P ν φ u) := by
  have hx : x ∈ fermionDomain P := ⟨u,admissible_wave he ha⟩
  have hh : particleCost P ν x = fullForm P ν φ u + controlShift ν * ‖x‖^2 := by
    rw [particle_eval ν he ha,wave_norm,norm_congr_ae he]
    rfl
  rw [ClosedEnergy,← hh]
  exact form_limit_extends (particleCore h) hx

theorem closed_energy_lower (h : Stable P ν) {b : ℝ} (hb : BoundAt P ν b)
    (hc : ClosedEnergy P ν x c) : b*‖x‖^2 ≤ c := by
  have hh : (b+controlShift ν)*‖x‖^2 ≤ c+controlShift ν*‖x‖^2 :=
    form_limit_lower (particleCore h) ((particle_bound_iff P ν b).mpr hb) hc
  linarith

theorem closed_energy_lower_iff (h : Stable P ν) (b : ℝ) :
    (∀ y e, ClosedEnergy P ν y e → b*‖y‖^2 ≤ e) ↔ BoundAt P ν b := by
  refine ⟨?_,fun hb _ _ he => closed_energy_lower h hb he⟩
  intro hb φ u hf ha
  obtain ⟨y,he⟩ := as_fermion (fermionic_ae hf) ha.measurable ha.finite
  have hh := hb _ _ (closed_energy_initial h he ha)
  rwa [wave_norm,norm_congr_ae he] at hh

theorem particle_limit_complete (h : Stable P ν) {u : ℕ → FermionSpace}
    (hu : ∀ n, ∃ c, ParticleLimit P ν (u n) c)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∃ c,
      ParticleLimit P ν (u n-u m) c ∧ c < ε) :
    ∃ x : FermionSpace, (∃ c, ParticleLimit P ν x c) ∧ Tendsto u atTop (𝓝 x) ∧
      ∃ b : ℕ → ℝ, (∀ n, ParticleLimit P ν (u n-x) (b n)) ∧ Tendsto b atTop (𝓝 0) :=
  closed_form_complete (particleCore h) hu hc

end
end Stability
