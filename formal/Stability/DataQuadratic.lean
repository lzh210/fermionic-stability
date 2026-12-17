import Stability.DataLinear

/-! Polynomial identity for the full shifted form on every real line
in the complex initial domain. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

lemma integrate_line {X : Type*} [MeasureSpace X] {A B C D : X → ℝ} {t : ℝ}
    (hi : Integrable A) (hj : Integrable B) (hk : Integrable C)
    (he : ∀ x, D x = (1-t)*A x + t*B x + (t^2-t)*C x) :
    (∫ x, D x) = (1-t)*(∫ x, A x) + t*(∫ x, B x) + (t^2-t)*(∫ x, C x) := by
  have hf : Integrable (fun x => (1-t)*A x + t*B x) :=
    (hi.const_mul _).add (hj.const_mul _)
  simp_rw [he]
  rw [integral_add hf (hk.const_mul _),integral_add (hi.const_mul _) (hj.const_mul _)]
  simp only [integral_const_mul]

lemma complex_line (z w : ℂ) (t : ℝ) : ‖z+(t:ℂ) • w‖^2 =
    (1-t)*‖z‖^2 + t*‖z+w‖^2 + (t^2-t)*‖w‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_mul,
    smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_ofReal]
  ring

lemma weighted_line {X : Type*} [MeasureSpace X] {f g : X → ℂ} {w : X → ℝ}
    (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => w x*‖f x‖^2)) (hj : Integrable (fun x => w x*‖g x‖^2)) (t : ℝ) :
    (∫ x, w x*‖(f+(t:ℂ) • g) x‖^2) = (1-t)*(∫ x, w x*‖f x‖^2) +
      t*(∫ x, w x*‖(f+g) x‖^2) + (t^2-t)*(∫ x, w x*‖g x‖^2) := by
  apply integrate_line hi (weighted_add hw hn hf hg hi hj) hj
  intro x
  rw [Pi.add_apply,Pi.smul_apply,complex_line,Pi.add_apply]
  ring

lemma mass_line {X : Type*} [MeasureSpace X] {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable (fun x => ‖f x‖^2))
    (hj : Integrable (fun x => ‖g x‖^2)) (t : ℝ) :
    massNorm (f+(t:ℂ) • g) = (1-t)*massNorm f + t*massNorm (f+g)+(t^2-t)*massNorm g := by
  simpa only [one_mul,massNorm] using weighted_line (w:=fun _ => 1) measurable_const
    (fun _ => zero_le_one) hf hg (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hj) t

lemma lab_cross_line (P : LabPoint) (u v : LabCharge) (x : Lab) (t : ℝ) :
    labCross P (u+(t:ℂ) • v) x = (1-t)*labCross P u x +
      t*labCross P (u+v) x + (t^2-t)*labCross P v x := by
  simp only [labCross,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem lab_T_line (P : LabPoint) {u v : Site → ℂ} (hu : Initial u) (hv : Initial v) (t : ℝ) :
    labT P (u+(t:ℂ) • v) = (1-t)*labT P u + t*labT P (u+v) + (t^2-t)*labT P v := by
  have hd := weighted_line (w:=labD P) (by unfold labD; fun_prop)
    (fun x => (lab_D_positive P x).le) hu.measurable hv.measurable
    (lab_diag_integrable P hu) (lab_diag_integrable P hv) t
  have hh := integrate_line (D:=labCross P (u+(t:ℂ) • v)) (t:=t) (lab_cross_integrable P hu)
    (lab_cross_integrable P (initial_add hu hv)) (lab_cross_integrable P hv)
    (fun x => lab_cross_line P u v x t)
  unfold labT labDiag
  rw [hd,hh]
  ring

theorem form_energy_line (P : LabPoint) (ν : ℝ) {x y : WaveData}
    (hx : Admissible P x.1 x.2) (hy : Admissible P y.1 y.2) (t : ℝ) :
    formEnergy P ν (x+(t:ℂ) • y) =
      (1-t)*formEnergy P ν x + t*formEnergy P ν (x+y)+(t^2-t)*formEnergy P ν y := by
  let f := regularPart P x.1 x.2
  let g := regularPart P y.1 y.2
  have hr : regularCost P (f+(t:ℂ) • g) = (1-t)*regularCost P f +
      t*regularCost P (f+g)+(t^2-t)*regularCost P g :=
    weighted_line (energy_measurable P) (fun a => (lab_energy_positive P a).le)
      (regular_part_measurable hx) (regular_part_measurable hy) hx.regular hy.regular _
  simp only [form_energy_rewrite,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    regular_part_add,regular_part_smul]
  dsimp only [f,g] at hr
  rw [hr,mass_line hx.measurable hy.measurable hx.finite hy.finite,
    mass_line hx.charge.measurable hy.charge.measurable (initial_L2 hx.charge) (initial_L2 hy.charge),
    lab_T_line P hx.charge hy.charge]
  ring

end
end Stability
