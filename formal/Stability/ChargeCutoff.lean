import Stability.LabSquare

/-! Compact momentum truncations converge in the charge form. The argument
uses absolute integrability of the three individual exchanges. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

lemma integral_tail_zero {X E : Type*} [MeasureSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → X → E} {g : X → E} (hg : Integrable g)
    (hf : ∀ n, Integrable (f n)) (hd : ∀ n x, f n x = 0 ∨ f n x = g x)
    (he : ∀ x, ∀ᶠ n in atTop, f n x = 0) :
    Tendsto (fun n => ∫ x, f n x) atTop (𝓝 0) := by
  rw [← integral_zero X E (μ:=volume)]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (hf n).aestronglyMeasurable) hg.norm
  · intro n
    filter_upwards with x
    rcases hd n x with h|h
    · rw [h,norm_zero]; exact norm_nonneg _
    rw [h]
  filter_upwards with x
  exact tendsto_const_nhds.congr' ((he x).mono fun _ h => h.symm)

def SiteBounded (R : ℝ) (v : LabCharge) : Prop :=
  ∀ q, v q ≠ 0 → initialWeight q < R

def chargeCore (u : LabCharge) (n : ℕ) :=
  {q | initialWeight q < n}.indicator u

def chargeTail (u : LabCharge) (n : ℕ) := u - chargeCore u n

variable {u : Site → ℂ}

lemma charge_core_initial (hu : Initial u) (n : ℕ) : Initial (chargeCore u n) := by
  have hm : MeasurableSet {q | initialWeight q < n} :=
    measurableSet_lt initial_weight_measurable measurable_const
  refine ⟨hu.measurable.indicator hm,?_⟩
  apply (hu.finite.indicator hm).congr
  filter_upwards with q
  by_cases h : initialWeight q < n <;> simp [chargeCore,Set.indicator,h]

lemma charge_core_bound (u : LabCharge) (n : ℕ) : SiteBounded n (chargeCore u n) := by
  intro q h
  by_contra hn
  exact h (Set.indicator_of_notMem (show q ∉ {q | initialWeight q < n} from hn) _)

lemma charge_tail_initial (hu : Initial u) (n : ℕ) : Initial (chargeTail u n) :=
  initial_sub hu (charge_core_initial hu n)

lemma charge_tail_eventual (u : LabCharge) (q : Site) : ∀ᶠ n in atTop, chargeTail u n q = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (initialWeight q)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : initialWeight q < n := hN.trans_le (by exact_mod_cast hn)
  simp [chargeTail,chargeCore,Set.indicator,hh]

lemma charge_tail_either (u : LabCharge) (n : ℕ) (q : Site) :
    chargeTail u n q = 0 ∨ chargeTail u n q = u q := by
  by_cases h : initialWeight q < n <;> simp [chargeTail,chargeCore,Set.indicator,h]

lemma charge_tail_diag (P : LabPoint) (hu : Initial u) :
    Tendsto (fun n => ∫ q, labDiag P (chargeTail u n) q) atTop (𝓝 0) := by
  apply integral_tail_zero (lab_diag_integrable P hu)
    (fun n => lab_diag_integrable P (charge_tail_initial hu n))
  · intro n q
    rcases charge_tail_either u n q with h|h <;> simp [labDiag,h]
  intro q
  filter_upwards [charge_tail_eventual u q] with n h
  simp [labDiag,h]

lemma charge_tail_exchange (P : LabPoint) {σ : Lab → Lab} (hu : Initial u)
    (hi : ∀ {v}, Initial v → Integrable (labTerm P σ v)) :
    Tendsto (fun n => ∫ x, labTerm P σ (chargeTail u n) x) atTop (𝓝 0) := by
  apply integral_tail_zero (hi hu) (fun n => hi (charge_tail_initial hu n))
  · intro n x
    rcases charge_tail_either u n (site x) with h|h <;>
      rcases charge_tail_either u n (site (σ x)) with k|k <;> simp [labTerm,h,k]
  intro x
  filter_upwards [charge_tail_eventual u (site x)] with n h
  simp [labTerm,h]

theorem charge_core_dense (P : LabPoint) (hu : Initial u) :
    Tendsto (fun n => labT P (u-chargeCore u n)) atTop (𝓝 0) := by
  have hd := charge_tail_diag P hu
  have hh := charge_tail_exchange P hu (σ:=heavySwap) (lab_heavy_integrable P)
  have hl := charge_tail_exchange P hu (σ:=lightSwap) (lab_light_integrable P)
  have hb := charge_tail_exchange P hu (σ:=bothSwap) (lab_double_integrable P)
  have hx := Complex.continuous_re.continuousAt.tendsto.comp ((hh.add hl).sub hb)
  have ht := hd.add (hx.const_mul (1/(2*π^2)))
  simp only [add_zero,sub_zero,Complex.zero_re,mul_zero,Function.comp_apply] at ht
  change Tendsto (fun n => labT P (chargeTail u n)) _ _
  simp only [labT,fun n => lab_cross_real P (charge_tail_initial hu n)]
  exact ht

end
end Stability
