import Stability.OddParameter

/-! Integration of the directional moment, including the confluent
case. The individual renormalized second moments are used only in
differences at fixed masses. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def angleDrop (m n d : ℝ) :=
  if d = 0 then 1/(3*(m+n)^2) else (1-(m+n)*atanQuot d (1/(m+n)))/d^2

def overlap2 (p q : Momentum) (m n : ℝ) :=
  (⟪p,q⟫-(m^2+n^2)/2)*overlap0 m n ‖p-q‖ -
    π^2*(m+n+(‖p‖^2-‖q‖^2)*(m-n)*angleDrop m n ‖p-q‖)

def momentRatio (a p q : Momentum) := ⟪a,p-q⟫ / ‖p-q‖^2
def directionCoef (a p q : Momentum) (m n : ℝ) :=
  ⟪a,q⟫ + momentRatio a p q * (m^2-n^2+‖p-q‖^2)/2

variable {m n : ℝ}

lemma mass_slope_integral (hm : 0 < m) (hn : 0 < n) (d : ℝ) :
    Integrable (massSlope m n d) massMeasure ∧ (∫ t, massSlope m n d t ∂massMeasure) = m-n := by
  have he : uIcc (0:ℝ) 1 = Icc (0:ℝ) 1 := uIcc_of_le zero_le_one
  have hh : ContinuousOn (massSlope m n d) (uIcc 0 1) := by
    unfold massSlope
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (mix_mass_pos hm hn (he ▸ ht) d)).ne'
  refine ⟨hh.intervalIntegrable.1,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => mix_mass_derivative hm hn d (he ▸ ht)) hh.intervalIntegrable,
    mix_mass_one n d hm,mix_mass_zero m d hn]

lemma ratio_dot (a p q : Momentum) : momentRatio a p q * ‖p-q‖^2 = ⟪a,p-q⟫ := by
  by_cases h : p = q
  · simp [h]
  have := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact div_mul_cancel₀ _ (by positivity : ‖p-q‖^2 ≠ 0)

lemma direction_identity (a p q : Momentum) (m n t : ℝ) :
    ⟪a,mixPoint p q t⟫*(π^2/mixMass m n ‖p-q‖ t) =
      directionCoef a p q m n * (π^2/mixMass m n ‖p-q‖ t) -
        (π^2*momentRatio a p q)*massSlope m n ‖p-q‖ t := by
  have he : mixPoint p q t = q+t • (p-q) := by unfold mixPoint; module
  rw [he,inner_add_right,real_inner_smul_right,← ratio_dot,directionCoef,massSlope]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma direction_integral (a p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    (∫ x, ⟪a,x⟫ * propOdd p q m n x) =
      directionCoef a p q m n * overlap0 m n ‖p-q‖ - π^2 * momentRatio a p q * (m-n) := by
  obtain ⟨hi,hv⟩ := mass_area hm hn ‖p-q‖
  obtain ⟨hj,hw⟩ := mass_slope_integral hm hn ‖p-q‖
  rw [directional_parameter a p q hm hn]
  simp_rw [direction_identity]
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,hv,hw]

lemma ratio_self (p q : Momentum) :
    2*⟪p,p-q⟫ = ‖p-q‖^2 + (‖p‖^2-‖q‖^2) := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  ring

theorem directional_identity (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    2*(∫ x, ⟪p,x⟫ * propOdd p q m n x) - invScale p m * overlap0 m n ‖p-q‖ =
      overlap2 p q m n + 2*π^2*n := by
  have hp : 0 < m+n := by positivity
  rw [direction_integral p p q hm hn,overlap2,directionCoef,invScale,momentRatio]
  by_cases h : p = q
  · subst q
    simp only [real_inner_self_eq_norm_sq,sub_self,norm_zero,
      overlap0,atanQuot,if_pos]
    field_simp
    ring
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [angleDrop,if_neg hd.ne',overlap0]
  have he : ⟪p,p-q⟫ = (‖p-q‖^2+(‖p‖^2-‖q‖^2))/2 := by linarith only [ratio_self p q]
  rw [he]
  field_simp
  rw [norm_sub_sq_real p q]
  ring

end
end Stability
