import Stability.Trace
import Stability.Angular

/-! Numerical constants derived from the exact critical equation. -/
open Real Set
namespace Stability
noncomputable section

def lightMass (r : ℝ) := 1/(1+ratio r)
def heavyD (b : ℝ) := 2*(1-b)/(2-b)
def lightLimit (b : ℝ) := (23/1000)*heavyD b

theorem critical_light {r : ℝ} (hr : 0 < r) (he : row r = 1) :
    lightMass r ∈ Ioc (0:ℝ) (137/2000) := by
  have hα := (root_bound hr he).1
  have h : 0 < 1+ratio r := by linarith
  refine ⟨div_pos one_pos h, ?_⟩
  rw [lightMass,div_le_iff₀ h]
  linarith

lemma light_parameters {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000)) :
    b < 1 ∧ 15*(b/(1+b)) ≤ 1 ∧ 241/250 ≤ heavyD b ∧
    b/(π^2*(1-b^2))*(π*(126/125)) ≤ lightLimit b := by
  have h₀ := hb.1
  have h₁ := hb.2
  have h₂ : 241/250 ≤ heavyD b := by
    rw [heavyD,le_div_iff₀ (by linarith)]
    linarith
  refine ⟨by linarith,?_,h₂,?_⟩
  · field_simp; linarith
  have hp : 0 < 1-b^2 := by nlinarith
  have hπ : 3.14*(1-(137/2000)^2) ≤ π*(1-b^2) :=
    mul_le_mul pi_gt_d2.le (sub_le_sub_left (pow_le_pow_left₀ h₀.le h₁ 2) _)
      (by norm_num) pi_pos.le
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤23/1000))
  field_simp
  linarith

lemma light_tangent {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000)) :
    tangent b ∈ Ioc (0:ℝ) (687/10000) := by
  have h₀ := hb.1
  have h₁ := hb.2
  have hp : 0 < 1-b^2 := by nlinarith
  unfold tangent
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hs : 9976/10000 ≤ √(1-b^2) := by
    rw [le_sqrt (by norm_num) hp.le]
    nlinarith
  linarith

theorem light_angular_rows {b x : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000))
    (hx : 0 ≤ x) :
    hOne (tangent b) x ≤ 147/10000*x^3 ∧ rowTrace (tangent b) x ≤ 442/10000*x^3 := by
  obtain ⟨h₀,h₁⟩ := light_tangent hb
  have hv := trace_estimates h₀ hx
  have hu : (tangent b)^3/rowScale (tangent b) ≤ 441/10000 := by
    rw [rowScale]
    have ha := mul_le_mul h₁ (add_le_add_right (pow_le_pow_left₀ h₀.le h₁ 2) 1)
      (by positivity) (by norm_num)
    field_simp
    linarith [pi_gt_d2]
  have he := hv.2.2.1.trans (mul_le_mul_of_nonneg_right hu (by positivity))
  constructor <;> linarith [hv.2.1,show 0 ≤ x^3 by positivity]

end
end Stability

