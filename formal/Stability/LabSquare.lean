import Stability.MSSharp

/-! Quadratic structure of the four-body charge on its initial domain. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

variable {u v : Site → ℂ}

lemma initial_weight_measurable : Measurable initialWeight := by
  unfold initialWeight
  fun_prop

lemma initial_add (hu : Initial u) (hv : Initial v) : Initial (u+v) :=
  ⟨hu.measurable.add hv.measurable,
    weighted_add initial_weight_measurable (fun _ => sqrt_nonneg _) hu.measurable hv.measurable
      hu.finite hv.finite⟩

lemma initial_sub (hu : Initial u) (hv : Initial v) : Initial (u-v) :=
  ⟨hu.measurable.sub hv.measurable,
    weighted_sub initial_weight_measurable (fun _ => sqrt_nonneg _) hu.measurable hv.measurable
      hu.finite hv.finite⟩

lemma initial_zero : Initial 0 := by
  refine ⟨measurable_zero,?_⟩
  simp

lemma initial_cmul (a : ℂ) (hu : Initial u) : Initial (a • u) := by
  refine ⟨(measurable_const (a:=a)).smul hu.measurable,?_⟩
  apply (hu.finite.const_mul (‖a‖^2)).congr
  filter_upwards with q
  rw [Pi.smul_apply,norm_smul,mul_pow]
  ring

lemma complex_parallelogram (z w : ℂ) :
    ‖z+w‖^2 + ‖z-w‖^2 = 2*(‖z‖^2+‖w‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_sub]
  ring

lemma weighted_parallelogram {X : Type*} [MeasureSpace X] {f g : X → ℂ}
    {w : X → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => w x*‖f x‖^2)) (hj : Integrable (fun x => w x*‖g x‖^2)) :
    (∫ x, w x*‖(f+g) x‖^2) + (∫ x, w x*‖(f-g) x‖^2) =
      2*((∫ x, w x*‖f x‖^2)+(∫ x, w x*‖g x‖^2)) := by
  rw [← integral_add (weighted_add hw hn hf hg hi hj) (weighted_sub hw hn hf hg hi hj),
    ← integral_add hi hj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply,← mul_add,complex_parallelogram]
  ring

lemma mass_parallelogram {X : Type*} [MeasureSpace X] {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable (fun x => ‖f x‖^2))
    (hj : Integrable (fun x => ‖g x‖^2)) :
    massNorm (f+g) + massNorm (f-g) = 2*(massNorm f+massNorm g) := by
  simpa only [massNorm,one_mul] using weighted_parallelogram (w:=fun _ => 1)
    measurable_const (fun _ => zero_le_one) hf hg (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hj)

lemma mass_cmul {X : Type*} [MeasureSpace X] (f : X → ℂ) (a : ℂ) :
    massNorm (a • f) = ‖a‖^2*massNorm f := by
  simp only [massNorm,Pi.smul_apply,norm_smul,mul_pow,integral_const_mul]

lemma cross_parallelogram (P : LabPoint) (u v : LabCharge) (x : Lab) :
    labCross P (u+v) x + labCross P (u-v) x = 2*(labCross P u x+labCross P v x) := by
  simp only [labCross,Pi.add_apply,Pi.sub_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im]
  ring

theorem lab_T_parallelogram (P : LabPoint) (hu : Initial u) (hv : Initial v) :
    labT P (u+v)+labT P (u-v) = 2*(labT P u+labT P v) := by
  have hd : (∫ q, labDiag P (u+v) q)+(∫ q, labDiag P (u-v) q) =
      2*((∫ q, labDiag P u q)+(∫ q, labDiag P v q)) :=
    weighted_parallelogram (w:=labD P) (by unfold labD; fun_prop)
      (fun x => (lab_D_positive P x).le) hu.measurable hv.measurable
      (lab_diag_integrable P hu) (lab_diag_integrable P hv)
  have he : (∫ x, labCross P (u+v) x)+(∫ x, labCross P (u-v) x) =
      2*((∫ x, labCross P u x)+(∫ x, labCross P v x)) := by
    rw [← integral_add (lab_cross_integrable P (initial_add hu hv))
      (lab_cross_integrable P (initial_sub hu hv)),
      ← integral_add (lab_cross_integrable P hu) (lab_cross_integrable P hv),← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (cross_parallelogram P u v))
  unfold labT
  linarith only [hd,congrArg (fun z => 1/(2*π^2)*z) he]

lemma cross_cmul (P : LabPoint) (u : LabCharge) (a : ℂ) (x : Lab) :
    labCross P (a • u) x = ‖a‖^2*labCross P u x := by
  simp only [labCross,Pi.smul_apply,smul_eq_mul,← mul_add,← mul_sub,map_mul,
    show conj a * conj (u (site x)) * (a * (u (site (heavySwap x)) +
      u (site (lightSwap x)) - u (site (bothSwap x)))) = conj a * a *
      (conj (u (site x)) * (u (site (heavySwap x)) + u (site (lightSwap x)) -
        u (site (bothSwap x)))) by ring,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]
  ring

theorem lab_T_cmul (P : LabPoint) (u : LabCharge) (a : ℂ) :
    labT P (a • u) = ‖a‖^2*labT P u := by
  have hd (q : Site) : labDiag P (a • u) q = ‖a‖^2*labDiag P u q := by
    simp only [labDiag,Pi.smul_apply,norm_smul,mul_pow]
    ring
  simp only [labT,hd,cross_cmul,integral_const_mul]
  ring

theorem lab_T_add_le {P : LabPoint} (hp : ChargeLower P) (hu : Initial u) (hv : Initial v) :
    labT P (u+v) ≤ 2*(labT P u + labT P v) := by
  linarith only [lab_T_parallelogram P hu hv,charge_lower_nonneg hp (initial_sub hu hv)]

end
end Stability
