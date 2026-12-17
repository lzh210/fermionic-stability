import Stability.FullForm

/-! Uniqueness of charge representatives for the particle form. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

lemma sub_energy_integrable {X : Type*} [MeasureSpace X] {u v : X → ℂ}
    (hu : Measurable u) (hv : Measurable v) {w : X → ℝ} (hw : Measurable w)
    (hn : ∀ x, 0 ≤ w x) (hi : Integrable (fun x => w x*‖u x‖^2))
    (hj : Integrable (fun x => w x*‖v x‖^2)) :
    Integrable (fun x => w x*‖u x-v x‖^2) := by
  apply ((hi.add hj).const_mul (2:ℝ)).mono' (by
    apply Measurable.aestronglyMeasurable
    fun_prop)
  filter_upwards with x
  have hp := hn x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ w x*‖u x-v x‖^2)]
  have he : ‖u x-v x‖^2 ≤ 2*(‖u x‖^2+‖v x‖^2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (norm_sub_le (u x) (v x))).trans
    nlinarith [sq_nonneg (‖u x‖-‖v x‖)]
  simpa only [Pi.add_apply,mul_add,mul_left_comm (2:ℝ) (w x)] using
    (mul_le_mul_of_nonneg_left he hp)

lemma singular_linear (P : LabPoint) (u v : Site → ℂ) :
    singularWave P (u-v) = singularWave P u - singularWave P v := by
  funext x
  rw [Pi.sub_apply,singularWave,singularWave,singularWave,← smul_sub]
  congr 1
  simp only [contacts,Pi.sub_apply]
  abel

theorem decomposition_unique {P : LabPoint} {u v : Site → ℂ} {ψ φ : Lab → ℂ}
    (hu : Admissible P ψ u) (hv : Admissible P φ v) (h : ψ =ᵐ[volume] φ) :
    u =ᵐ[volume] v := by
  have ha := hu.charge.measurable
  have hb := hv.charge.measurable
  have hs : Integrable (fun q => ‖(u-v) q‖^2) := by
    simpa only [one_mul,Pi.sub_apply] using sub_energy_integrable ha hb
      (w:=fun _ => 1) measurable_const (fun _ => zero_le_one)
      (by simpa only [one_mul] using initial_L2 hu.charge)
      (by simpa only [one_mul] using initial_L2 hv.charge)
  have hf : Measurable (regularPart P ψ u) :=
    hu.measurable.sub (singular_measurable P ha)
  have hg : Measurable (regularPart P φ v) :=
    hv.measurable.sub (singular_measurable P hb)
  have he := sub_energy_integrable hg hf (w:=labEnergy P) (by unfold labEnergy; fun_prop)
    (fun x => (lab_energy_positive P x).le) hv.regular hu.regular
  have hi : Integrable (regularEnergy P (singularWave P (u-v))) := by
    rw [singular_linear]
    apply he.congr
    filter_upwards [h] with x hx
    simp only [regularPart,regularEnergy,Pi.sub_apply,hx]
    rw [show φ x-singularWave P v x-(φ x-singularWave P u x) =
      singularWave P u x-singularWave P v x by abel]
  filter_upwards [singular_unique hs hi] with q hq
  exact sub_eq_zero.mp hq

end
end Stability
