import Stability.ParticleEnergy

/-! Closability in the particle space, including the two critical mass
ratios. A single fixed choice of positive shift works for each coupling. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def ParticleClosable (P : LabPoint) (ν : ℝ) : Prop :=
  ∀ w : ℕ → WaveData, (∀ n, Admissible P (w n).1 (w n).2) →
    Tendsto (fun n => massNorm (w n).1) atTop (𝓝 0) →
    EnergyCauchy (formEnergy P ν) w →
    Tendsto (fun n => formEnergy P ν (w n)) atTop (𝓝 0)

variable {P : LabPoint} {ν : ℝ} {w : ℕ → WaveData}

theorem form_cauchy_components (h : Stable P ν) (hw : ∀ n, Admissible P (w n).1 (w n).2)
    (hc : EnergyCauchy (formEnergy P ν) w) :
    EnergyCauchy (regularCost (controlPoint P ν))
      (fun n => regularPart (controlPoint P ν) (w n).1 (w n).2) ∧
    EnergyCauchy (labT (controlPoint P ν)) (fun n => (w n).2) ∧
    EnergyCauchy massNorm (fun n => (w n).2) := by
  have hb (n m : ℕ) := form_energy_controls h (x:=w n - w m) (admissible_sub (hw n) (hw m))
  refine ⟨?_,?_,?_⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [← regular_part_sub]
    exact (hb n m).1.trans_lt (hN n hn m hm)
  · intro ε hε
    obtain ⟨N,hN⟩ := hc (4*π^2*ε) (by positivity)
    exact ⟨N,fun n hn m hm => lt_of_mul_lt_mul_left
      ((hb n m).2.1.trans_lt (hN n hn m hm)) (by positivity)⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc (8*π^2*ε) (by positivity)
  exact ⟨N,fun n hn m hm => lt_of_mul_lt_mul_left
    ((hb n m).2.2.trans_lt (hN n hn m hm)) (by positivity)⟩

theorem particle_closable (h : Stable P ν) : ParticleClosable P ν := by
  intro w hw hl hc
  obtain ⟨hr,ht,hm⟩ := form_cauchy_components h (w:=w) hw hc
  have ha := fun n => control_admissible ν (hw n)
  obtain ⟨hu,hf⟩ := vanishing_components (u:=fun n => (w n).2) (ψ:=fun n => (w n).1) ha hl hm hr
  have hp := control_charge_lower h
  have hi := charge_closable_of_positive (P:=controlPoint P ν)
    (fun _ hq => charge_lower_nonneg hp hq) (fun n => (w n).2) (fun n => (hw n).charge) hu ht
  have hh := hf.add ((hi.add (hu.const_mul ν)).const_mul (8*π^2))
  simpa only [mul_zero,add_zero,fun n => form_energy_eq ν (x:=w n) (hw n)] using hh

theorem sharp_closability {α : ℝ} (h : CriticalRatio α) (P : LabPoint) (ν : ℝ) :
    (Stable P ν ∧ ParticleClosable P ν) ↔ P.a/(1-P.a) ∈ Icc (1/α) α := by
  rw [← (sharp_threshold h P ν).1]
  exact ⟨And.left,fun hs => ⟨hs,particle_closable hs⟩⟩

theorem closable_threshold :
    ∃ α : ℝ, CriticalRatio α ∧ (∀ β, CriticalRatio β → β = α) ∧
    13.6069656978993 < α ∧ α < 13.6069656978995 ∧
    ∀ (P : LabPoint) (ν : ℝ),
      ((Stable P ν ∧ ParticleClosable P ν) ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
      (P.a/(1-P.a) ∈ Icc (1/α) α →
        ChargeClosable P ∧ BoundAt P ν (-2500*(max 0 (-ν))^2)) ∧
      (P.a/(1-P.a) ∉ Icc (1/α) α → Unbounded P ν) := by
  obtain ⟨α,h,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket h
  exact ⟨α,h,hu,hl,hr,fun P ν => ⟨sharp_closability h P ν,fun hm =>
    ⟨sharp_charge_closable h hm,(sharp_threshold h P ν).2.1 hm⟩,
      (sharp_threshold h P ν).2.2⟩⟩

end
end Stability
