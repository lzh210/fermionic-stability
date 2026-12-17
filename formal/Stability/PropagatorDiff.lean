import Stability.InvertedMoment

/-! Cancellations for the second moment. Individual vector moments
can diverge. We pair opposite signs before integration. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def propDiff (p : Momentum) (m : ℝ) (x : Momentum) :=
  propagator p m x - propagator (-p) m x
def propOdd (p q : Momentum) (m n : ℝ) (x : Momentum) :=
  (propProd p q m n x-propProd (-p) (-q) m n x)/2

variable {m n : ℝ}

lemma prop_den_add (p x : Momentum) (m : ℝ) :
    propDen p m x + propDen (-p) m x = 2*(‖x‖^2+invScale p m) := by
  simp only [propDen,norm_sub_sq_real,norm_neg,inner_neg_right,invScale]
  ring

lemma prop_den_diff (p x : Momentum) (m : ℝ) :
    propDen (-p) m x - propDen p m x = 4*⟪p,x⟫ := by
  simp only [propDen,norm_sub_sq_real,norm_neg,inner_neg_right,real_inner_comm x p]
  ring

lemma prop_diff_factor (p x : Momentum) (hm : 0 < m) :
    propDiff p m x = 4*⟪p,x⟫*propagator p m x*propagator (-p) m x := by
  have := prop_den_pos p hm x
  have := prop_den_pos (-p) hm x
  rw [propDiff,propagator,propagator,← prop_den_diff p x m]
  field_simp

lemma prop_sum_factor (p x : Momentum) (hm : 0 < m) :
    propagator p m x+propagator (-p) m x =
      2*(‖x‖^2+invScale p m)*propagator p m x*propagator (-p) m x := by
  have := prop_den_pos p hm x
  have := prop_den_pos (-p) hm x
  rw [propagator,propagator,← prop_den_add]
  field_simp
  ring

lemma prop_diff_radius (p x : Momentum) (hm : 0 < m) :
    ‖x‖^2 * propDiff p m x =
      2*⟪p,x⟫*(propagator p m x+propagator (-p) m x)-invScale p m*propDiff p m x := by
  rw [prop_diff_factor p x hm,prop_sum_factor p x hm]
  ring

lemma prop_diff_domination (a p x : Momentum) (hm : 0 < m) :
    |⟪a,x⟫ * propDiff p m x| ≤ 2*‖a‖*‖p‖*(propagator p m x+propagator (-p) m x) := by
  have h := prop_positive p hm x
  have h' := prop_positive (-p) hm x
  have hi := (inv_scale_pos p hm).le
  rw [prop_diff_factor p x hm,prop_sum_factor p x hm]
  simp only [abs_mul,abs_of_pos h,abs_of_pos h',abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply le_trans (b:=‖a‖*‖x‖*(4*(‖p‖*‖x‖)*propagator p m x*propagator (-p) m x))
  · gcongr <;> exact abs_real_inner_le_norm _ _
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg p)) hi)
    (mul_nonneg h.le h'.le)]

lemma prop_diff_direction (a p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun x => ⟪a,x⟫ * propDiff p m x * propagator q n x) := by
  have hi := (prop_overlap_zero p q hm hn).1
  have hj := (prop_overlap_zero (-p) q hm hn).1
  apply ((hi.add hj).const_mul (2*‖a‖*‖p‖)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold propDiff propagator propDen; fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (prop_positive q hn x)]
  simp only [Pi.add_apply,propProd]
  exact (mul_le_mul_of_nonneg_right (prop_diff_domination a p x hm)
    (prop_positive q hn x).le).trans_eq (by ring)

theorem odd_direction_integrable (a p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun x => ⟪a,x⟫ * propOdd p q m n x) := by
  have hi := prop_diff_direction a p q hm hn
  have hj := prop_diff_direction a q (-p) hn hm
  apply ((hi.add hj).div_const 2).congr
  filter_upwards with x
  simp only [Pi.add_apply,propDiff,propOdd,propProd]
  ring

end
end Stability
