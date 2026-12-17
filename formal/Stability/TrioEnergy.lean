import Stability.TrioData

/-! A common positive shift controls all three components of the
trimer energy. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

variable {P R : LabPoint} {ν : ℝ} {x y : TrioData}

lemma trio_energy_mass (h : TrioStable P ν) (hx : TrioAdmissible P x.1 x.2) :
    massNorm x.1 ≤ trioFormEnergy P ν x := by
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  have hl := trio_full_lower hα ((trio_threshold hα P ν).1.mp h) hx ν
  have hh : 1 ≤ -64*(max 0 (-ν))^2 + controlShift ν := by
    linarith only [shift_large ν,sq_nonneg (max 0 (-ν))]
  unfold trioFormEnergy
  linarith only [hl,mul_le_mul_of_nonneg_right hh (mass_norm_nonneg x.1)]

lemma trio_shift_stable (h : TrioStable P ν) (ha : R.a = P.a) (η : ℝ) :
    TrioStable R η := by
  obtain ⟨α,hα,_⟩ := critical_ratio_unique
  rw [(trio_threshold hα R η).1,ha]
  exact (trio_threshold hα P ν).1.mp h

lemma trio_energy_eq (ν : ℝ) (h : TrioAdmissible P x.1 x.2) :
    trioFormEnergy P ν x = weightedCost (trioEnergy P.a (controlShift ν))
      (trioRegular (controlPoint P ν) x.1 x.2) +
      4*π^2*(trioT P.a (controlShift ν) x.2 + ν*massNorm x.2) := by
  rw [trioFormEnergy,← (trio_full_shift (P:=P) (R:=controlPoint P ν) rfl h ν).2,
    trioForm,weightedCost]
  simp only [trioDensity,controlPoint,withShift]
  ring

lemma trio_energy_controls (h : TrioStable P ν) (ha : TrioAdmissible P x.1 x.2) :
    weightedCost (trioEnergy P.a (controlShift ν)) (trioRegular (controlPoint P ν) x.1 x.2)
      ≤ trioFormEnergy P ν x ∧
    2*π^2*trioT P.a (controlShift ν) x.2 ≤ trioFormEnergy P ν x ∧
    4*π^2*massNorm x.2 ≤ trioFormEnergy P ν x := by
  have hR := trio_shift_stable (P:=P) (R:=controlPoint P ν) h rfl ν
  have hc := trio_control hR ha.charge
  rw [show √(controlPoint P ν).μ = 100*(|ν|+1) from Real.sqrt_sq (by positivity)] at hc
  have hs := mass_norm_nonneg x.2
  have hh : trioT (controlPoint P ν).a (controlPoint P ν).μ x.2 / 2 + massNorm x.2 ≤
      trioT (controlPoint P ν).a (controlPoint P ν).μ x.2 + ν*massNorm x.2 := by
    linarith only [hc,mul_le_mul_of_nonneg_right (neg_le_abs ν) hs,
      mul_nonneg (abs_nonneg ν) hs,hs]
  have hp := trio_positive hR ha.charge
  simp only [controlPoint,withShift] at hp hh
  have hr : 0 ≤ weightedCost (trioEnergy P.a (controlShift ν))
      (trioRegular (controlPoint P ν) x.1 x.2) :=
    by
      have hn (p : Pair3) : 0 ≤ trioEnergy P.a (controlShift ν) p :=
        (trio_energy_pos (controlPoint P ν) p).le
      exact integral_nonneg fun p => mul_nonneg (hn p) (sq_nonneg _)
  have hl := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*π^2)
  rw [trio_energy_eq ν (x:=x) ha]
  have h₁ : 0 ≤ 4*π^2*massNorm x.2 := by positivity
  have h₂ : 0 ≤ 2*π^2*trioT P.a (controlShift ν) x.2 := by positivity
  exact ⟨by linarith only [hl,h₁,h₂],by linarith only [hr,hl,h₁],by linarith only [hr,hl,h₂]⟩

lemma trio_energy_scale (ν : ℝ) (a : ℂ) (hx : TrioAdmissible P x.1 x.2) :
    trioFormEnergy P ν (a • x) = ‖a‖^2*trioFormEnergy P ν x := by
  simp only [trioFormEnergy,trioForm,Prod.smul_fst,Prod.smul_snd,
    trio_density_scale,Pi.smul_apply,smul_eq_mul,integral_const_mul,
    trio_T_cmul P hx.charge,mass_cmul]
  ring

lemma trio_energy_line (ν : ℝ) (hx : TrioAdmissible P x.1 x.2) (hy : TrioAdmissible P y.1 y.2)
    (t : ℝ) :
    trioFormEnergy P ν (x+(t:ℂ) • y) =
      (1-t)*trioFormEnergy P ν x + t*trioFormEnergy P ν (x+y)+(t^2-t)*trioFormEnergy P ν y := by
  have hr := weighted_line (trio_energy_measurable P.a P.μ) (fun p => (trio_energy_pos P p).le)
    (trio_regular_measurable_of_data hx) (trio_regular_measurable_of_data hy)
    hx.regular hy.regular t
  simp only [trioFormEnergy,trioForm,trioDensity,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,trio_regular_add,trio_regular_smul]
  rw [hr,mass_line hx.measurable hy.measurable hx.finite hy.finite,
    mass_line hx.charge.1 hy.charge.1 (trio_initial_iff.mp hx.charge).2
      (trio_initial_iff.mp hy.charge).2,trio_T_line P hx.charge hy.charge]
  ring

end
end Stability

