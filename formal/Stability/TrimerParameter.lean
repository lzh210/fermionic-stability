import Stability.Resolvent
import Stability.Angular

/-! A Feynman parameter with exponent 3/2. This gives the trimer row
on the vector of the three coordinate functions without a spherical
harmonic decomposition. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 850000

def trimerParam (A B t : ℝ) := 3*t^2/(√(t^2*A+(1-t^2)*B))^5

lemma quadratic_mix_positive {A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : t ∈ uIcc (0:ℝ) 1) : 0 < t^2*A+(1-t^2)*B := by
  rw [uIcc_of_le zero_le_one] at ht
  have hn : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  rcases ht.1.eq_or_lt with h|h
  · simpa [← h] using hB
  positivity

lemma trimer_parameter_integral {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (trimerParam A B) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, trimerParam A B t) = 1/((√A)^3*B) := by
  let f := fun t : ℝ => t^3 / ((√(t^2*A+(1-t^2)*B))^3*B)
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (trimerParam A B t) t := by
    have hp := quadratic_mix_positive hA hB ht
    have ht := hasDerivAt_id' t
    have hh := (((ht.pow 2).mul_const A).add (((ht.pow 2).const_sub 1).mul_const B)).sqrt hp.ne'
    have hv := (ht.pow 3).div ((hh.pow 3).mul_const B)
      (by change (√(t^2*A+(1-t^2)*B))^3*B ≠ 0; positivity)
    unfold f trimerParam
    convert hv using 1
    norm_num
    field_simp
    have he := Real.sq_sqrt hp.le
    linear_combination -t^2*he
  have hv : ContinuousOn (trimerParam A B) (uIcc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht =>
      pow_ne_zero 5 (Real.sqrt_pos.mpr (quadratic_mix_positive hA hB ht)).ne')
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hv.intervalIntegrable
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hg
  have he : (∫ t in Ioo (0:ℝ) 1, trimerParam A B t) = 1/((√A)^3*B) := by
    rw [hg]; simp [f]
  exact ⟨positive_integral_integrable (by rw [he]; positivity),he⟩

def fifthRadial (d r : ℝ) := 1/(√(r^2+d))^5

lemma fifth_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun r : ℝ => r/√(r^2+d)) atTop (𝓝 1) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hs := (((hi.pow 2).const_mul d).const_add 1).sqrt
  have hh := hs.inv₀ (by simp)
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have he : 1+d*(r^2)⁻¹ = (r^2+d)/r^2 := by field_simp
  rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq hr.le,inv_div]

lemma fifth_radial_integral {d : ℝ} (hd : 0 < d) :
    (∫ r in Ioi (0:ℝ), r^2*fifthRadial d r) = 1/(3*d) := by
  let f := fun r : ℝ => (r/√(r^2+d))^3/(3*d)
  have der (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt f (r^2*fifthRadial d r) r := by
    have hp : 0 < r^2+d := by positivity
    have ht := hasDerivAt_id' r
    have hh := ((ht.div (((ht.pow 2).add_const d).sqrt hp.ne')
      (by change √(r^2+d) ≠ 0; positivity)).pow 3).div_const (3*d)
    unfold f fifthRadial
    convert hh using 1
    norm_num
    field_simp
    linear_combination -r^2*(Real.sq_sqrt hp.le)
  have hl : Tendsto f atTop (𝓝 (1/(3*d))) := by
    simpa only [one_pow] using ((fifth_limit hd).pow 3).div_const (3*d)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' der
    (fun r _ => by unfold fifthRadial; positivity) hl]
  simp [f]

def fifthDensity (d : ℝ) (z : Momentum) := fifthRadial d ‖z‖

theorem fifth_integral {d : ℝ} (hd : 0 < d) :
    Integrable (fifthDensity d) ∧ (∫ z, fifthDensity d z) = 4*π/(3*d) := by
  have he : (∫ z, fifthDensity d z) = 4*π/(3*d) := by
    unfold fifthDensity
    rw [momentum_radial (fifthRadial d),fifth_radial_integral hd]
    ring
  exact ⟨positive_integral_integrable (by rw [he]; positivity),he⟩

end
end Stability
