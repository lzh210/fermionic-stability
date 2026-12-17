import Stability.Normalization
import Stability.Assembly

/-! Stability of the first kind. A single negative charge gives
unboundedness on normalized fermionic waves for all finite couplings.
The theorem is stated at any fixed auxiliary shift. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def BoundAt (P : LabPoint) (ν C : ℝ) : Prop :=
  ∀ (ψ : Lab → ℂ) (u : Site → ℂ), Fermionic ψ → Admissible P ψ u →
    C*massNorm ψ ≤ fullForm P ν ψ u

def Stable (P : LabPoint) (ν : ℝ) : Prop := ∃ C, BoundAt P ν C

def Unbounded (P : LabPoint) (ν : ℝ) : Prop :=
  ∀ target : ℝ, ∃ (ψ : Lab → ℂ) (u : Site → ℂ), Fermionic ψ ∧ Admissible P ψ u ∧
    massNorm ψ = 1 ∧ fullForm P ν ψ u < target

theorem unstable_of_unbounded {P : LabPoint} {ν : ℝ} (h : Unbounded P ν) :
    ¬ Stable P ν := by
  rintro ⟨C,hC⟩
  obtain ⟨ψ,u,hf,ha,hn,hE⟩ := h C
  have hh := hC ψ u hf ha
  rw [hn,mul_one] at hh
  exact hE.not_ge hh

theorem negative_charge_unbounded {P R : LabPoint} (ha : R.a = P.a) {u : Site → ℂ}
    (hu : Initial u) (hn : labT P u < 0) (ν : ℝ) : Unbounded R ν := by
  obtain ⟨v,hv,hT,hV⟩ := normalize_negative hu hn
  have hE : fullForm P 0 (singularWave P v) v < 0 := by
    rw [singular_form,hV,mul_one,zero_mul,add_zero]
    exact add_neg (neg_neg_of_pos P.shift) (mul_neg_of_pos_of_neg (by positivity) hT)
  intro target
  obtain ⟨s,hs,hh⟩ := collapse hE (8*π^2*ν*massNorm v) target
  let Q := dilatePoint P hs
  let w := dilateCharge s v
  let ψ := singularWave Q w
  have hQ : R.a = Q.a := ha
  obtain ⟨had,he⟩ := full_shift hQ (singular_admissible Q (initial_dilate hs hv)) ν
  refine ⟨ψ,w,singular_fermionic Q w,had,(dilate_singular_norm P hs v).trans hV,?_⟩
  exact he.trans_lt ((dilate_singular_form P hs v ν).trans_lt hh)

theorem bound_at_shift_iff {P R : LabPoint} (ha : R.a = P.a) (ν : ℝ) :
    BoundAt P ν (-R.μ) ↔ ∀ u : Site → ℂ, Initial u → 0 ≤ labT R u + ν*massNorm u := by
  constructor
  · intro h u hu
    have hg := singular_admissible R hu
    obtain ⟨hi,he⟩ := full_shift ha.symm hg ν
    have hh := h _ _ (singular_fermionic R u) hi
    rw [he,singular_form] at hh
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 8*π^2)
    linarith only [hh]
  intro h ψ u _ hu
  obtain ⟨hi,he⟩ := full_shift ha hu ν
  have hn : 0 ≤ ∫ x, fullDensity R ψ u x :=
    integral_nonneg fun x => mul_nonneg (lab_energy_positive R x).le (sq_nonneg _)
  have hh := mul_nonneg (show 0 ≤ 8*π^2 by positivity) (h u hu.charge)
  rw [← he,fullForm]
  linarith

theorem unitary_stable_iff (P : LabPoint) :
    Stable P 0 ↔ ∀ u : Site → ℂ, Initial u → 0 ≤ labT P u := by
  constructor
  · intro h u hu
    by_contra! hn
    exact unstable_of_unbounded (negative_charge_unbounded (R:=P) rfl hu hn 0) h
  intro h
  refine ⟨-P.μ,(bound_at_shift_iff (P:=P) (R:=P) rfl 0).mpr ?_⟩
  simpa only [zero_mul,add_zero]

theorem finite_coupling_unbounded {P : LabPoint} (h : ¬ Stable P 0) (ν : ℝ) :
    Unbounded P ν := by
  rw [unitary_stable_iff] at h
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  exact negative_charge_unbounded (P:=P) (R:=P) rfl hu hn ν

theorem stability_from_unit {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hc : CriticalUnit r) {P : LabPoint}
    (h₀ : 1/(ratio r) ≤ P.a/(1-P.a)) (h₁ : P.a/(1-P.a) ≤ ratio r) (ν : ℝ) :
    BoundAt P ν (-2500*(max 0 (-ν))^2) := by
  intro ψ u _ h
  exact closed_interval_from_unit hr he hc h₀ h₁ h ν

end
end Stability
