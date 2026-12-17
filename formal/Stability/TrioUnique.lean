import Stability.TrioShift
import Stability.QuadraticDomain

/-! Rigidity of the regular-plus-singular decomposition. The lemma on
the singular vector only requires square integrability of the charge.
It applies to limits at critical mass as well. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 620000

variable {P : LabPoint} {u v : Momentum → ℂ} {ψ : Pair3 → ℂ}

lemma trio_energy_measurable (a m : ℝ) : Measurable (trioEnergy a m) := by
  unfold trioEnergy trimerKinetic
  fun_prop

lemma trio_singular_sub (P : LabPoint) (u v : Vector3) :
    trioSingular P (u-v) = trioSingular P u - trioSingular P v := by
  funext p
  simp only [trioSingular,trioJump,Pi.sub_apply,← smul_sub]
  congr 1
  abel

lemma trio_regular_measurable (P : LabPoint) (h : Measurable ψ) (hu : Measurable u) :
    Measurable (trioRegular P ψ u) := h.sub (trio_singular_measurable P hu)

lemma trio_regular_singular (P : LabPoint) (u : Vector3) (p : Pair3) :
    trioEnergy P.a P.μ p * ‖trioSingular P u p‖^2 =
      ‖trioJump u p‖^2/trioEnergy P.a P.μ p := by
  have he := trio_energy_pos P p
  rw [trio_singular_sq,trioGap,trioKernel]
  field_simp

lemma trio_free_divergence (P : LabPoint) (x : Momentum) :
    ¬ Integrable (fun y => 1/trioEnergy P.a P.μ (x,y)) := by
  intro hi
  have hx := (sqrt_pos.mpr P.shift).trans_le (trio_D_lower P.pos P.small _ x)
  apply resolvent_divergence hx
  simp only [trio_energy_square P.pos P.small P.shift.le] at hi
  simpa only [sub_add_cancel] using hi.comp_sub_right (P.a • x)

lemma trio_jump_am_gm (P : LabPoint) (u : Vector3) (x y : Momentum) :
    ‖u x‖^2/trioEnergy P.a P.μ (x,y) ≤
    2*(‖trioJump u (x,y)‖^2/trioEnergy P.a P.μ (x,y) + ‖u y‖^2/P.μ) := by
  have hv : ‖u x‖ ≤ ‖trioJump u (x,y)‖ + ‖u y‖ := by
    simpa only [trioJump,sub_sub_cancel,add_comm] using norm_sub_le (u y) (u y-u x)
  have hh : ‖u x‖^2 ≤ 2*(‖trioJump u (x,y)‖^2+‖u y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
      (by nlinarith [sq_nonneg (‖trioJump u (x,y)‖-‖u y‖)])
  refine (div_le_div_of_nonneg_right hh (trio_energy_pos P (x,y)).le).trans ?_
  rw [mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_left (sq_nonneg _) P.shift
      (trio_energy_lower P.pos P.small _ _))) (by norm_num)

theorem trio_singular_unique (hu : Integrable (fun x => ‖u x‖^2))
    (he : Integrable (fun p => trioEnergy P.a P.μ p * ‖trioSingular P u p‖^2)) :
    u =ᵐ[volume] 0 := by
  simp only [trio_regular_singular,Measure.volume_eq_prod] at he
  filter_upwards [he.prod_right_ae] with x hx
  change u x = 0
  by_contra hn
  have hi : Integrable (fun y => ‖u x‖^2/trioEnergy P.a P.μ (x,y)) := by
    apply ((hx.add (hu.div_const P.μ)).const_mul 2).mono'
    · apply Measurable.aestronglyMeasurable
      simp only [trio_energy_square P.pos P.small P.shift.le]
      fun_prop
    filter_upwards with y
    have hp := trio_energy_pos P (x,y)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖u x‖^2/trioEnergy P.a P.μ (x,y))]
    exact trio_jump_am_gm P u x y
  apply trio_free_divergence P x
  apply (hi.div_const (‖u x‖^2)).congr
  filter_upwards with y
  field_simp

theorem trio_unique (hu : TrioAdmissible P ψ u) (hv : TrioAdmissible P ψ v) :
    u =ᵐ[volume] v := by
  have hi : Integrable (fun x => ‖(u-v) x‖^2) := by
    simpa only [one_mul] using weighted_sub (w:=fun _ => 1) measurable_const
      (fun _ => zero_le_one) hu.charge.1 hv.charge.1
      (by simpa only [one_mul] using (trio_initial_iff.mp hu.charge).2)
      (by simpa only [one_mul] using (trio_initial_iff.mp hv.charge).2)
  have he : trioSingular P (u-v) = trioRegular P ψ v - trioRegular P ψ u := by
    rw [trio_singular_sub,trioRegular,trioRegular]
    abel
  have hj := weighted_sub (trio_energy_measurable P.a P.μ) (fun p => (trio_energy_pos P p).le)
    (trio_regular_measurable P hv.measurable hv.charge.1)
    (trio_regular_measurable P hu.measurable hu.charge.1) hv.regular hu.regular
  rw [← he] at hj
  filter_upwards [trio_singular_unique hi hj] with x hx
  exact sub_eq_zero.mp hx

end
end Stability

