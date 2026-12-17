import Stability.FermionDomain

/-! Descent of the shifted form to the physical Hilbert space.
All values are used on fermionDomain. The extension by zero elsewhere
serves only to make the scalar function total. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

open scoped Classical in
def particleCost (P : LabPoint) (ν : ℝ) (x : FermionSpace) : ℝ :=
  if h : ∃ u, Admissible P (waveOf x) u then
    formEnergy P ν (waveOf x,h.choose)
  else 0

variable {P R : LabPoint} {ν : ℝ} {x y : FermionSpace}

lemma particle_eval (ν : ℝ) {φ : Wave} {u : LabCharge}
    (he : waveOf x =ᵐ[volume] φ) (h : Admissible P φ u) :
    particleCost P ν x = formEnergy P ν (φ,u) := by
  have h₀ : ∃ v, Admissible P (waveOf x) v := ⟨_,admissible_wave he h⟩
  rw [particleCost,dif_pos h₀,formEnergy,formEnergy]
  dsimp only
  rw [full_unique ν h₀.choose_spec h he,norm_congr_ae he]

lemma particle_value (ν : ℝ) {u : LabCharge} (h : Admissible P (waveOf x) u) :
    particleCost P ν x = fullForm P ν (waveOf x) u + controlShift ν * ‖x‖^2 := by
  rw [particle_eval ν (x:=x) EventuallyEq.rfl h,wave_norm]
  rfl

lemma particle_shift (ha : R.a = P.a) (ν : ℝ) (x : FermionSpace) :
    particleCost R ν x = particleCost P ν x := by
  by_cases h : x ∈ fermionDomain P
  · obtain ⟨u,hu⟩ := (fermion_domain_def _ _).mp h
    obtain ⟨hv,he⟩ := full_shift ha hu ν
    rw [particle_value ν hv,particle_value ν hu,he]
  have hk : x ∉ fermionDomain R := by rwa [fermion_domain_shift ha]
  rw [fermion_domain_def] at hk h
  simp only [particleCost,dif_neg hk,dif_neg h]

lemma particle_scale (ν : ℝ) (hx : x ∈ fermionDomain P) (a : ℂ) :
    particleCost P ν (a • x) = ‖a‖^2 * particleCost P ν x := by
  obtain ⟨u,hu⟩ := (fermion_domain_def _ _).mp hx
  rw [particle_eval ν (wave_smul a x) (admissible_smul a hu),
    particle_eval ν (x:=x) EventuallyEq.rfl hu]
  exact form_energy_scale P ν a (waveOf x,u)

lemma particle_line (ν : ℝ) (hx : x ∈ fermionDomain P) (hy : y ∈ fermionDomain P) (t : ℝ) :
    particleCost P ν (x+(t:ℂ) • y) =
      (1-t)*particleCost P ν x + t*particleCost P ν (x+y)+(t^2-t)*particleCost P ν y := by
  obtain ⟨u,hu⟩ := (fermion_domain_def _ _).mp hx
  obtain ⟨v,hv⟩ := (fermion_domain_def _ _).mp hy
  have he : waveOf (x+(t:ℂ) • y) =ᵐ[volume] waveOf x + (t:ℂ) • waveOf y :=
    (wave_add _ _).trans (EventuallyEq.rfl.add (wave_smul _ _))
  rw [particle_eval ν he (admissible_add hu (admissible_smul _ hv)),
    particle_eval ν (x:=x) EventuallyEq.rfl hu,particle_eval ν (x:=y) EventuallyEq.rfl hv,
    particle_eval ν (wave_add x y) (admissible_add hu hv)]
  exact form_energy_line P ν (x:=(waveOf x,u)) (y:=(waveOf y,v)) hu hv t

lemma particle_bound_iff (P : LabPoint) (ν b : ℝ) :
    (∀ x ∈ fermionDomain P, (b+controlShift ν)*‖x‖^2 ≤ particleCost P ν x) ↔
      BoundAt P ν b := by
  constructor
  · intro h φ u hf ha
    obtain ⟨x,he⟩ := as_fermion (fermionic_ae hf) ha.measurable ha.finite
    have hb := h x ⟨u,admissible_wave he ha⟩
    rw [particle_eval ν he ha,wave_norm,norm_congr_ae he,formEnergy] at hb
    dsimp only at hb
    linarith
  rintro h x ⟨u,hu⟩
  rw [particle_value ν hu,wave_norm]
  linarith only [bound_at_ae h (wave_fermionic x) hu]

lemma particle_lower (h : Stable P ν) (hx : x ∈ fermionDomain P) :
    ‖x‖^2 ≤ particleCost P ν x := by
  obtain ⟨u,hu⟩ := (fermion_domain_def _ _).mp hx
  rw [wave_norm,particle_eval ν (x:=x) EventuallyEq.rfl hu]
  exact form_energy_mass h (x:=(waveOf x,u)) (wave_fermionic x) hu

theorem particle_cost_closable (h : Stable P ν) {w : ℕ → FermionSpace}
    (hw : ∀ n, w n ∈ fermionDomain P) (hl : Tendsto w atTop (𝓝 0))
    (hc : EnergyCauchy (particleCost P ν) w) :
    Tendsto (fun n => particleCost P ν (w n)) atTop (𝓝 0) := by
  choose u hu using fun n => (fermion_domain_def _ _).mp (hw n)
  let v : ℕ → WaveData := fun n => (waveOf (w n),u n)
  have he (n : ℕ) : particleCost P ν (w n) = formEnergy P ν (v n) :=
    particle_eval ν EventuallyEq.rfl (hu n)
  simp_rw [he]
  apply particle_closable h v hu
  · have h0 := hl.norm.pow 2
    simpa only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,wave_norm,v]
      using h0
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N,fun n hn m hm => ?_⟩
  have hk := hN n hn m hm
  rw [particle_eval ν (wave_sub _ _) (admissible_sub (hu n) (hu m))] at hk
  exact hk

def particleCore (h : Stable P ν) : FormCore FermionSpace where
  domain := fermionDomain P
  value := particleCost P ν
  dense := fermion_domain_dense P
  lower := particle_lower h
  scale := particle_scale ν
  line := particle_line ν
  closable := fun _ => particle_cost_closable h

end
end Stability
