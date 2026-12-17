import Stability.OverlapZero

/-! The inverse-square weighted moment of two resolvents is another
zeroth moment after an inversion at the singularity. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def invScale (p : Momentum) (m : ℝ) := ‖p‖^2+m^2
def invPole (p : Momentum) (m : ℝ) := (invScale p m)⁻¹ • p
def invWidth (p : Momentum) (m : ℝ) := m/invScale p m
def overlapNeg (p q : Momentum) (m n : ℝ) :=
  overlap0 (invWidth p m) (invWidth q n) ‖invPole p m-invPole q n‖ /
    (invScale p m * invScale q n)

variable {m n : ℝ} {x : Momentum}

lemma inv_scale_pos (p : Momentum) (hm : 0 < m) : 0 < invScale p m := by
  unfold invScale; positivity

lemma inv_width_pos (p : Momentum) (hm : 0 < m) : 0 < invWidth p m :=
  div_pos hm (inv_scale_pos p hm)

lemma kelvin_den (p : Momentum) (hm : 0 < m) (hx : x ≠ 0) :
    propDen p m (kelvin x) =
      (invScale p m/‖x‖^2)*propDen (invPole p m) (invWidth p m) x := by
  have hp := inv_scale_pos p hm
  have hr := norm_pos_iff.mpr hx
  rw [propDen,propDen,norm_sub_sq_real,norm_sub_sq_real,kelvin_norm,kelvin_apply,
    real_inner_smul_left,invPole,invWidth,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  field_simp
  unfold invScale
  ring

lemma kelvin_propagator (p : Momentum) (hm : 0 < m) (hx : x ≠ 0) :
    propagator p m (kelvin x) =
      (‖x‖^2/invScale p m)*propagator (invPole p m) (invWidth p m) x := by
  rw [propagator,kelvin_den p hm hx,propagator,one_div,mul_inv,inv_div,one_div]

theorem inverse_overlap (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    (∫ x, invSquare x * propProd p q m n x) = overlapNeg p q m n := by
  rw [kelvin_integral (fun x => invSquare x * propProd p q m n x),overlapNeg,
    ← (prop_overlap_zero (invPole p m) (invPole q n) (inv_width_pos p hm) (inv_width_pos q hn)).2,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [momentum_ne_zero] with x hx
  rw [invSquare,kelvin_norm,propProd,propProd,kelvin_propagator p hm hx,kelvin_propagator q hn hx]
  have hp := inv_scale_pos p hm
  have hq := inv_scale_pos q hn
  field_simp

theorem translated_inverse_overlap (h p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun x => invSquare (x+h) * propProd p q m n x) ∧
    (∫ x, invSquare (x+h) * propProd p q m n x) = overlapNeg (p+h) (q+h) m n := by
  have he : (∫ x, invSquare (x+h) * propProd p q m n x) = overlapNeg (p+h) (q+h) m n := by
    rw [← integral_sub_right_eq_self (fun x => invSquare (x+h) * propProd p q m n x) h,
      ← inverse_overlap _ _ hm hn]
    simp only [propProd,propagator,propDen,sub_add_cancel,sub_sub,add_comm h p,add_comm h q]
  refine ⟨?_,he⟩
  by_contra hn'
  rw [integral_undef hn'] at he
  have hp : 0 < overlapNeg (p+h) (q+h) m n :=
    div_pos (overlap_zero_pos (inv_width_pos _ hm) (inv_width_pos _ hn) (norm_nonneg _))
      (mul_pos (inv_scale_pos _ hm) (inv_scale_pos _ hn))
  exact hp.ne he

end
end Stability
