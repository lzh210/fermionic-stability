import Stability.StableInterval
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Positive dilations of the charge and wave functions in the laboratory
coordinates. In nine dimensions the squared charge norm grows linearly,
while the two parts of the charge form grow quadratically. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
local instance siteHaar : Measure.IsAddHaarMeasure (volume : Measure Site) := by
  let m : Measure Momentum := volume
  letI := Measure.prod.instIsAddHaarMeasure m m
  exact Measure.prod.instIsAddHaarMeasure m (m.prod m)

local instance labHaar : Measure.IsAddHaarMeasure (volume : Measure Lab) := by
  let m : Measure Momentum := volume
  letI := Measure.prod.instIsAddHaarMeasure m m
  exact Measure.prod.instIsAddHaarMeasure (m.prod m) (m.prod m)
set_option maxHeartbeats 800000

lemma site_dimension : Module.finrank ℝ Site = 9 := by
  simp [Site,Momentum,Module.finrank_prod]

lemma lab_dimension : Module.finrank ℝ Lab = 12 := by
  simp [Lab,Momentum,Module.finrank_prod]

def dilateCharge (s : ℝ) (u : LabCharge) (q : Site) := (s^4)⁻¹ • u (s⁻¹ • q)
def dilatePoint (P : LabPoint) {s : ℝ} (hs : 0 < s) := withShift P (s^2*P.μ)
  (mul_pos (sq_pos_of_pos hs) P.shift)

variable {s : ℝ}

lemma dilate_apply (hs : 0 < s) (u : LabCharge) (q : Site) :
    dilateCharge s u (s • q) = (s^4)⁻¹ • u q := by
  rw [dilateCharge,inv_smul_smul₀ hs.ne']

lemma dilate_weight (hs : 0 < s) (q : Site) :
    initialWeight (s • q) ≤ (1+s)*initialWeight q := by
  have hp := (initial_weight_lower q).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [initial_weight_sq,mul_pow,initial_weight_sq]
  simp only [Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_of_nonneg hs.le]
  have h : 0 ≤ (1+s)^2-s^2 := by nlinarith
  linarith [mul_nonneg h (show 0 ≤ ‖q.1‖^2+‖q.2.1‖^2+‖q.2.2‖^2 by positivity),
    sq_nonneg s]

lemma initial_dilate (hs : 0 < s) {u : Site → ℂ} (hu : Initial u) :
    Initial (dilateCharge s u) := by
  have hm := hu.measurable
  refine ⟨by unfold dilateCharge; fun_prop,?_⟩
  apply (integrable_comp_smul_iff volume _ hs.ne').mp
  apply (hu.finite.const_mul ((1+s)*((s^4)⁻¹)^2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold initialWeight dilateCharge; fun_prop
  filter_upwards with q
  rw [dilate_apply hs,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (s^4)⁻¹),mul_pow,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ initialWeight (s • q) from Real.sqrt_nonneg _) (by positivity))]
  exact (mul_le_mul_of_nonneg_right (dilate_weight hs q) (by positivity :
    0 ≤ ((s^4)⁻¹)^2*‖u q‖^2)).trans_eq (by ring)

lemma integral_dilate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    (hs : 0 < s) (f g : X → ℝ) (c : ℝ) (h : ∀ x, g (s • x) = c*f x) :
    (∫ x, g x) = s^(Module.finrank ℝ X)*c*(∫ x, f x) := by
  have he : g = fun x => c*f (s⁻¹ • x) := by
    funext x
    simpa only [smul_inv_smul₀ hs.ne'] using h (s⁻¹ • x)
  rw [he,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume f hs.le,
    smul_eq_mul]
  ring

theorem dilate_charge_norm (hs : 0 < s) (u : LabCharge) :
    massNorm (dilateCharge s u) = s*massNorm u := by
  have hh : ∀ q, ‖dilateCharge s u (s • q)‖^2 = (s^8)⁻¹*‖u q‖^2 := by
    intro q
    rw [dilate_apply hs,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (s^4)⁻¹)]
    ring
  unfold massNorm
  rw [integral_dilate hs (fun q => ‖u q‖^2) (fun q => ‖dilateCharge s u q‖^2) _ hh,
    site_dimension]
  field_simp

lemma dilate_lab_energy (P : LabPoint) (hs : 0 < s) (x : Lab) :
    labEnergy (dilatePoint P hs) (s • x) = s^2*labEnergy P x := by
  simp only [labEnergy,dilatePoint,withShift,Prod.smul_fst,Prod.smul_snd,norm_smul,
    Real.norm_of_nonneg hs.le]
  ring

lemma dilate_lab_D (P : LabPoint) (hs : 0 < s) (q : Site) :
    labD (dilatePoint P hs) (s • q) = s*labD P q := by
  apply (sq_eq_sq₀ (lab_D_positive _ _).le (mul_nonneg hs.le (lab_D_positive P q).le)).mp
  rw [lab_D_sq,mul_pow,lab_D_sq]
  simp only [dilatePoint,withShift,Prod.smul_fst,Prod.smul_snd,norm_smul,
    Real.norm_of_nonneg hs.le]
  ring

lemma dilate_site (s : ℝ) (x : Lab) : site (s • x) = s • site x := by
  simp [site,smul_add]

lemma dilate_heavy (s : ℝ) (x : Lab) : heavySwap (s • x) = s • heavySwap x := rfl
lemma dilate_light (s : ℝ) (x : Lab) : lightSwap (s • x) = s • lightSwap x := rfl
lemma dilate_both (s : ℝ) (x : Lab) : bothSwap (s • x) = s • bothSwap x := rfl

lemma dilate_diag (P : LabPoint) (hs : 0 < s) (u : LabCharge) (q : Site) :
    labDiag (dilatePoint P hs) (dilateCharge s u) (s • q) = (s^7)⁻¹*labDiag P u q := by
  rw [labDiag,dilate_lab_D P hs,dilate_apply hs,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (s^4)⁻¹),labDiag]
  field_simp

lemma dilate_cross (P : LabPoint) (hs : 0 < s) (u : LabCharge) (x : Lab) :
    labCross (dilatePoint P hs) (dilateCharge s u) (s • x) = (s^10)⁻¹*labCross P u x := by
  simp only [labCross,dilate_lab_energy P hs,dilate_heavy,dilate_light,dilate_both,
    dilate_site,dilate_apply hs,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,
    Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have := lab_energy_positive P x
  field_simp

theorem dilate_T (P : LabPoint) (hs : 0 < s) (u : LabCharge) :
    labT (dilatePoint P hs) (dilateCharge s u) = s^2*labT P u := by
  unfold labT
  rw [integral_dilate hs _ _ _ (dilate_diag P hs u),
    integral_dilate hs _ _ _ (dilate_cross P hs u),site_dimension,lab_dimension]
  field_simp

end
end Stability
