import Stability.TrioDomain

/-! Descent of the shifted form to the physical Hilbert space.
All values are used on trioDomain. The extension by zero elsewhere
serves only to make the scalar function total. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

open scoped Classical in
def trioParticleCost (P : LabPoint) (ν : ℝ) (x : TrioSpace) : ℝ :=
  if h : ∃ u, TrioAdmissible P (trioWaveOf x) u then
    trioFormEnergy P ν (trioWaveOf x,h.choose)
  else 0

variable {P R : LabPoint} {ν : ℝ} {x y : TrioSpace}

lemma trio_particle_eval (ν : ℝ) {φ : TrioWave} {u : Vector3}
    (he : trioWaveOf x =ᵐ[volume] φ) (h : TrioAdmissible P φ u) :
    trioParticleCost P ν x = trioFormEnergy P ν (φ,u) := by
  have h₀ : ∃ v, TrioAdmissible P (trioWaveOf x) v := ⟨_,trio_admissible_wave he h⟩
  rw [trioParticleCost,dif_pos h₀,trioFormEnergy,trioFormEnergy]
  dsimp only
  rw [trio_full_unique ν h₀.choose_spec h he,norm_congr_ae he]

lemma trio_particle_value (ν : ℝ) {u : Vector3} (h : TrioAdmissible P (trioWaveOf x) u) :
    trioParticleCost P ν x = trioForm P ν (trioWaveOf x) u + controlShift ν * ‖x‖^2 := by
  rw [trio_particle_eval ν (x:=x) EventuallyEq.rfl h,trio_wave_norm]
  rfl

lemma trio_particle_shift (ha : R.a = P.a) (ν : ℝ) (x : TrioSpace) :
    trioParticleCost R ν x = trioParticleCost P ν x := by
  by_cases h : x ∈ trioDomain P
  · obtain ⟨u,hu⟩ := (trio_domain_def _ _).mp h
    obtain ⟨hv,he⟩ := trio_full_shift ha hu ν
    rw [trio_particle_value ν hv,trio_particle_value ν hu,he]
  have hk : x ∉ trioDomain R := by rwa [trio_domain_shift ha]
  rw [trio_domain_def] at hk h
  simp only [trioParticleCost,dif_neg hk,dif_neg h]

lemma trio_particle_scale (ν : ℝ) (hx : x ∈ trioDomain P) (a : ℂ) :
    trioParticleCost P ν (a • x) = ‖a‖^2 * trioParticleCost P ν x := by
  obtain ⟨u,hu⟩ := (trio_domain_def _ _).mp hx
  rw [trio_particle_eval ν (trio_wave_smul a x) (trio_admissible_smul a hu),
    trio_particle_eval ν (x:=x) EventuallyEq.rfl hu]
  exact trio_energy_scale ν (x:=(trioWaveOf x,u)) a hu

lemma trio_particle_line (ν : ℝ) (hx : x ∈ trioDomain P) (hy : y ∈ trioDomain P) (t : ℝ) :
    trioParticleCost P ν (x+(t:ℂ) • y) =
      (1-t)*trioParticleCost P ν x + t*trioParticleCost P ν (x+y)+(t^2-t)*trioParticleCost P ν y := by
  obtain ⟨u,hu⟩ := (trio_domain_def _ _).mp hx
  obtain ⟨v,hv⟩ := (trio_domain_def _ _).mp hy
  have he : trioWaveOf (x+(t:ℂ) • y) =ᵐ[volume] trioWaveOf x + (t:ℂ) • trioWaveOf y :=
    (trio_wave_add _ _).trans (EventuallyEq.rfl.add (trio_wave_smul _ _))
  rw [trio_particle_eval ν he (trio_admissible_add hu (trio_admissible_smul _ hv)),
    trio_particle_eval ν (x:=x) EventuallyEq.rfl hu,trio_particle_eval ν (x:=y) EventuallyEq.rfl hv,
    trio_particle_eval ν (trio_wave_add x y) (trio_admissible_add hu hv)]
  exact trio_energy_line ν (x:=(trioWaveOf x,u)) (y:=(trioWaveOf y,v)) hu hv t

lemma trio_particle_bound_iff (P : LabPoint) (ν b : ℝ) :
    (∀ x ∈ trioDomain P, (b+controlShift ν)*‖x‖^2 ≤ trioParticleCost P ν x) ↔
      TrioBound P ν b := by
  constructor
  · intro h φ u hf ha
    obtain ⟨x,he⟩ := as_trio (trio_ae hf) ha.measurable ha.finite
    have hb := h x ⟨u,trio_admissible_wave he ha⟩
    rw [trio_particle_eval ν he ha,trio_wave_norm,norm_congr_ae he,trioFormEnergy] at hb
    dsimp only at hb
    linarith
  rintro h x ⟨u,hu⟩
  rw [trio_particle_value ν hu,trio_wave_norm]
  linarith only [trio_bound_ae h (trio_wave_fermionic x) hu]

lemma trio_particle_lower (h : TrioStable P ν) (hx : x ∈ trioDomain P) :
    ‖x‖^2 ≤ trioParticleCost P ν x := by
  obtain ⟨u,hu⟩ := (trio_domain_def _ _).mp hx
  rw [trio_wave_norm,trio_particle_eval ν (x:=x) EventuallyEq.rfl hu]
  exact trio_energy_mass h (x:=(trioWaveOf x,u)) hu

theorem trio_particle_cost_closable (h : TrioStable P ν) {w : ℕ → TrioSpace}
    (hw : ∀ n, w n ∈ trioDomain P) (hl : Tendsto w atTop (𝓝 0))
    (hc : EnergyCauchy (trioParticleCost P ν) w) :
    Tendsto (fun n => trioParticleCost P ν (w n)) atTop (𝓝 0) := by
  choose u hu using fun n => (trio_domain_def _ _).mp (hw n)
  let v : ℕ → TrioData := fun n => (trioWaveOf (w n),u n)
  have he (n : ℕ) : trioParticleCost P ν (w n) = trioFormEnergy P ν (v n) :=
    trio_particle_eval ν EventuallyEq.rfl (hu n)
  simp_rw [he]
  apply trio_closable h v hu
  · have h0 := hl.norm.pow 2
    simpa only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,trio_wave_norm,v]
      using h0
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N,fun n hn m hm => ?_⟩
  have hk := hN n hn m hm
  rw [trio_particle_eval ν (trio_wave_sub _ _) (trio_admissible_sub (hu n) (hu m))] at hk
  exact hk

def trioParticleCore (h : TrioStable P ν) : FormCore TrioSpace where
  domain := trioDomain P
  value := trioParticleCost P ν
  dense := trio_domain_dense P
  lower := trio_particle_lower h
  scale := trio_particle_scale ν
  line := trio_particle_line ν
  closable := fun _ => trio_particle_cost_closable h

end
end Stability
