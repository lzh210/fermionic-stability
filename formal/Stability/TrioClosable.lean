import Stability.TrioEnergy

/-! Sequential closability in the three-particle Hilbert norm. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 670000

def TrioClosable (P : LabPoint) (ν : ℝ) : Prop :=
  ∀ w : ℕ → TrioData, (∀ n, TrioAdmissible P (w n).1 (w n).2) →
    Tendsto (fun n => massNorm (w n).1) atTop (𝓝 0) →
    EnergyCauchy (trioFormEnergy P ν) w →
    Tendsto (fun n => trioFormEnergy P ν (w n)) atTop (𝓝 0)

variable {P : LabPoint} {ν : ℝ} {w : ℕ → TrioData}

lemma trio_cauchy_components (h : TrioStable P ν)
    (hw : ∀ n, TrioAdmissible P (w n).1 (w n).2) (hc : EnergyCauchy (trioFormEnergy P ν) w) :
    EnergyCauchy (weightedCost (trioEnergy P.a (controlShift ν)))
      (fun n => trioRegular (controlPoint P ν) (w n).1 (w n).2) ∧
    EnergyCauchy (trioT P.a (controlShift ν)) (fun n => (w n).2) ∧
    EnergyCauchy massNorm (fun n => (w n).2) := by
  have hb (n m : ℕ) := trio_energy_controls h (x:=w n - w m)
    (trio_admissible_sub (hw n) (hw m))
  refine ⟨?_,?_,?_⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [← trio_regular_sub]
    exact (hb n m).1.trans_lt (hN n hn m hm)
  · intro ε hε
    obtain ⟨N,hN⟩ := hc (2*π^2*ε) (by positivity)
    exact ⟨N,fun n hn m hm => lt_of_mul_lt_mul_left
      ((hb n m).2.1.trans_lt (hN n hn m hm)) (by positivity)⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc (4*π^2*ε) (by positivity)
  exact ⟨N,fun n hn m hm => lt_of_mul_lt_mul_left
    ((hb n m).2.2.trans_lt (hN n hn m hm)) (by positivity)⟩

theorem trio_closable (h : TrioStable P ν) : TrioClosable P ν := by
  intro w hw hl hc
  obtain ⟨hr,ht,hm⟩ := trio_cauchy_components h (w:=w) hw hc
  let R := controlPoint P ν
  have ha := fun n => (trio_full_shift (P:=P) (R:=R) rfl (hw n) ν).1
  obtain ⟨hu,hf⟩ := singular_completion_injective (u:=fun n => (w n).2) (ψ:=fun n => (w n).1)
    (trio_singular_map R) R.shift (trio_energy_lower R.pos R.small _) (trio_energy_measurable _ _)
    (fun n => (ha n).measurable) (fun n => (ha n).finite) (fun n => (ha n).charge.1)
    (fun n => (trio_initial_iff.mp (ha n).charge).2) (fun n => (ha n).regular) hl hm hr
  have hi := trio_charge_closable (trio_shift_stable (R:=R) h rfl ν) (fun n => (w n).2)
    (fun n => (hw n).charge) hu ht
  have hh := hf.add ((hi.add (hu.const_mul ν)).const_mul (4*π^2))
  simp only [mul_zero,add_zero] at hh
  simp_rw [fun n => trio_energy_eq ν (x:=w n) (hw n)]
  exact hh

theorem trio_closable_iff {α : ℝ} (h : CriticalRatio α) (P : LabPoint) (ν : ℝ) :
    (TrioStable P ν ∧ TrioClosable P ν ∧ TrioChargeClosable P) ↔ P.a/(1-P.a) ≤ α := by
  rw [← (trio_threshold h P ν).1]
  exact ⟨And.left,fun hs => ⟨hs,trio_closable hs,trio_charge_closable hs⟩⟩

end
end Stability

