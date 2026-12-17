import Stability.ReciprocalLaw

/-! The analogous probability law for double exchange. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 540000

def doubleProb (z : Momentum) := 1/(2*π^2)*resolventProduct 0 1 z

lemma double_prob_integral : (∫ z, doubleProb z) = 1 := by
  unfold doubleProb
  rw [integral_const_mul,(resolvent_integral le_rfl zero_lt_one).2]
  field_simp
  ring

lemma double_prob_kelvin {z : Momentum} (hz : z ≠ 0) :
    doubleProb (kelvin z) = ‖z‖^6 * doubleProb z := by
  have hp := norm_pos_iff.mpr hz
  simp only [doubleProb,resolventProduct,kelvin_norm,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,one_pow]
  field_simp
  ring

theorem double_prob_moment : radiusMoment doubleProb = 4/π-1 := by
  let f := fun s => 1/(2*π^2) * (1/(s^2*(s^2+1))) * qRad s
  have he : radiusMoment doubleProb = ∫ z : Momentum, f ‖z‖ := by
    simp [radiusMoment,doubleProb,f,resolventProduct]
  have hh : (∫ s in Ioi (0:ℝ), s^2*f s) = 1/(2*π^2)*(2-π/2) := by
    rw [← q_rad_double,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hp : 0 < s := hs
    dsimp only [f]
    rw [add_comm 1 (s^2)]
    field_simp
  rw [he,momentum_radial f,hh]
  field_simp
  ring

theorem double_reciprocal_law : ReciprocalLaw doubleProb := by
  refine ⟨fun _ => by unfold doubleProb resolventProduct; positivity,double_prob_integral,
    fun _ hz => double_prob_kelvin hz,?_⟩
  rw [double_prob_moment,mem_Icc]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ pi_pos]
    linarith [pi_lt_d20]
  rw [sub_le_iff_le_add,div_le_iff₀ pi_pos]
  linarith [pi_gt_d20]

end
end Stability
