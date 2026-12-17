import Stability.TrioValue
import Stability.FormVariational

/-! The closed three-particle form as a relation on physical waves and
energies. This definition refers only to the initial form and convergence.
The Hilbert space construction proves completeness and uniqueness. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

def TrioParticleLimit (P : LabPoint) (ν : ℝ) (x : TrioSpace) (c : ℝ) : Prop :=
  ∃ u : ℕ → TrioSpace, (∀ n, u n ∈ trioDomain P) ∧ Tendsto u atTop (𝓝 x) ∧
    EnergyCauchy (trioParticleCost P ν) u ∧ Tendsto (fun n => trioParticleCost P ν (u n)) atTop (𝓝 c)

def TrioClosedEnergy (P : LabPoint) (ν : ℝ) (x : TrioSpace) (E : ℝ) : Prop :=
  TrioParticleLimit P ν x (E + controlShift ν * ‖x‖^2)

variable {P R : LabPoint} {ν : ℝ} {x : TrioSpace} {c d : ℝ}

lemma trio_particle_limit_shift (ha : R.a = P.a) (ν : ℝ) (x : TrioSpace) (c : ℝ) :
    TrioParticleLimit R ν x c ↔ TrioParticleLimit P ν x c := by
  rw [TrioParticleLimit,TrioParticleLimit,trio_domain_shift ha,
    show trioParticleCost R ν = trioParticleCost P ν from funext (trio_particle_shift ha ν)]

theorem trio_closed_energy_shift (ha : R.a = P.a) (ν : ℝ) (x : TrioSpace) (c : ℝ) :
    TrioClosedEnergy R ν x c ↔ TrioClosedEnergy P ν x c := trio_particle_limit_shift ha ν x _

theorem trio_closed_energy_iff (h : TrioStable P ν) :
    TrioClosedEnergy P ν x c ↔ ∃ v : FormSpace (trioParticleCore h),
      formMap (trioParticleCore h) v = x ∧ ‖v‖^2 - controlShift ν * ‖x‖^2 = c := by
  change FormLimit (trioParticleCore h) x (c+controlShift ν*‖x‖^2) ↔ _
  rw [form_limit_iff]
  simp only [sub_eq_iff_eq_add]

theorem trio_closed_energy_single (h : TrioStable P ν) (hc : TrioClosedEnergy P ν x c)
    (hd : TrioClosedEnergy P ν x d) : c = d :=
  add_right_cancel (form_limit_unique (trioParticleCore h) hc hd)

theorem trio_closed_energy_initial (h : TrioStable P ν) {φ : TrioWave} {u : Vector3}
    (he : trioWaveOf x =ᵐ[volume] φ) (ha : TrioAdmissible P φ u) :
    TrioClosedEnergy P ν x (trioForm P ν φ u) := by
  have hx : x ∈ trioDomain P := ⟨u,trio_admissible_wave he ha⟩
  have hh : trioParticleCost P ν x = trioForm P ν φ u + controlShift ν * ‖x‖^2 := by
    rw [trio_particle_eval ν he ha,trio_wave_norm,norm_congr_ae he]
    rfl
  rw [TrioClosedEnergy,← hh]
  exact form_limit_extends (trioParticleCore h) hx

theorem trio_closed_energy_lower (h : TrioStable P ν) {b : ℝ} (hb : TrioBound P ν b)
    (hc : TrioClosedEnergy P ν x c) : b*‖x‖^2 ≤ c := by
  have hh : (b+controlShift ν)*‖x‖^2 ≤ c+controlShift ν*‖x‖^2 :=
    form_limit_lower (trioParticleCore h) ((trio_particle_bound_iff P ν b).mpr hb) hc
  linarith

theorem trio_closed_energy_lower_iff (h : TrioStable P ν) (b : ℝ) :
    (∀ y e, TrioClosedEnergy P ν y e → b*‖y‖^2 ≤ e) ↔ TrioBound P ν b := by
  refine ⟨?_,fun hb _ _ he => trio_closed_energy_lower h hb he⟩
  intro hb φ u hf ha
  obtain ⟨y,he⟩ := as_trio (trio_ae hf) ha.measurable ha.finite
  have hh := hb _ _ (trio_closed_energy_initial h he ha)
  rwa [trio_wave_norm,norm_congr_ae he] at hh

theorem trio_particle_limit_complete (h : TrioStable P ν) {u : ℕ → TrioSpace}
    (hu : ∀ n, ∃ c, TrioParticleLimit P ν (u n) c)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∃ c,
      TrioParticleLimit P ν (u n-u m) c ∧ c < ε) :
    ∃ x : TrioSpace, (∃ c, TrioParticleLimit P ν x c) ∧ Tendsto u atTop (𝓝 x) ∧
      ∃ b : ℕ → ℝ, (∀ n, TrioParticleLimit P ν (u n-x) (b n)) ∧ Tendsto b atTop (𝓝 0) :=
  closed_form_complete (trioParticleCore h) hu hc

end
end Stability
