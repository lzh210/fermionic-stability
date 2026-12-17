import Stability.CompactTests

/-! Weak testing of the charge form against a fixed compactly supported
charge. The second moment is finite on these test charges. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

variable {u v : Site → ℂ} {σ : Lab → Lab} {R : ℝ}

def diagMixed (P : LabPoint) (u v : LabCharge) (q : Site) :=
  labD P q * (u q*conj (v q)).re

lemma diag_test_bare (P : LabPoint) (hm : Measurable u)
    (hu : Integrable (fun q => ‖u q‖^2)) (hv : Initial v) (hr : SiteBounded R v) :
    Integrable (diagMixed P u v) ∧
    ‖∫ q, diagMixed P u v q‖^2 ≤ massNorm u * ∫ q, (labD P q)^2*‖v q‖^2 := by
  have hn := hv.measurable
  have hi : Integrable (fun q => (labD P q)^2*‖v q‖^2) := by
    apply ((initial_L2 hv).const_mul ((√(1+P.μ)*R)^2)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold labD; fun_prop
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases he : v q = 0
    · simp [he]
    have hh := (lab_diag_upper P q).trans
      (mul_le_mul_of_nonneg_left (hr q he).le (sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lab_D_positive P q).le hh 2) (sq_nonneg _)
  apply integral_quadratic _ hu hi
  · filter_upwards with q
    refine ⟨sq_nonneg _,by positivity,?_⟩
    rw [diagMixed,Real.norm_eq_abs,sq_abs,mul_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
      (u q * conj (v q))) 2
    rw [sq_abs,norm_mul,Complex.norm_conj,mul_pow] at hh
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  apply Measurable.aestronglyMeasurable
  unfold diagMixed labD
  fun_prop

lemma diag_test_bound (P : LabPoint) (hu : Initial u) (hv : Initial v) (hr : SiteBounded R v) :
    Integrable (diagMixed P u v) ∧
    ‖∫ q, diagMixed P u v q‖^2 ≤ massNorm u * ∫ q, (labD P q)^2*‖v q‖^2 :=
  diag_test_bare P hu.measurable (initial_L2 hu) hv hr

lemma diag_test_diff (P : LabPoint) (hu : Initial u) (hv : Initial v) (hr : SiteBounded R v) :
    (∫ q, labDiag P (u-v) q) = (∫ q, labDiag P u q) + (∫ q, labDiag P v q) -
      2*∫ q, diagMixed P u v q := by
  have he : labDiag P (u-v) = labDiag P u + labDiag P v - (2:ℝ) • diagMixed P u v := by
    funext q
    simp only [labDiag,diagMixed,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
    ring
  have hi := lab_diag_integrable P hu
  have hj := lab_diag_integrable P hv
  rw [he,integral_sub' (hi.add hj) ((diag_test_bound P hu hv hr).1.smul _),integral_add' hi hj]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]

lemma test_mixed_diff (P : LabPoint) (hs : LabPermutation σ)
    (hu : Initial u) (hv : Initial v) (hr : SiteBounded R v)
    (hi : Integrable (labTerm P σ u)) (hj : Integrable (labTerm P σ v)) :
    (∫ x, (labTerm P σ (u-v) x).re) =
      (∫ x, (labTerm P σ u x).re)+(∫ x, (labTerm P σ v x).re) -
      2*∫ x, testMixed P σ u v x := by
  have he : (fun x => (labTerm P σ (u-v) x).re) = (fun x => (labTerm P σ u x).re) +
      (fun x => (labTerm P σ v x).re) - (testMixed P σ u v + testMixed P σ u v ∘ σ) := by
    funext x
    simp only [labTerm,testMixed,Pi.sub_apply,Pi.add_apply,Complex.smul_re,smul_eq_mul,
      map_sub,mul_sub,sub_mul,Complex.sub_re,Function.comp_apply,hs.energy,hs.involutive x,
      Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have ht := (test_mixed_bound P hs hu hv hr).1
  have hk := hs.preserving.integrable_comp_of_integrable ht
  have hx : (∫ x, (testMixed P σ u v ∘ σ) x) = ∫ x, testMixed P σ u v x :=
    hs.preserving.integral_comp (involution_embedding hs.preserving.measurable hs.involutive) _
  have hi' : Integrable (fun x => (labTerm P σ u x).re) := hi.re
  have hj' : Integrable (fun x => (labTerm P σ v x).re) := hj.re
  rw [he,integral_sub' (hi'.add hj') (ht.add hk),integral_add' hi' hj',integral_add' ht hk,hx,two_mul]

lemma cross_real_parts (P : LabPoint) (hu : Initial u) :
    (∫ x, labCross P u x) = (∫ x, (labTerm P heavySwap u x).re) +
      (∫ x, (labTerm P lightSwap u x).re) - (∫ x, (labTerm P bothSwap u x).re) := by
  rw [lab_cross_real P hu,Complex.sub_re,Complex.add_re]
  exact congrArg₂ (·-·) (congrArg₂ (·+·) (integral_re (lab_heavy_integrable P hu)).symm
    (integral_re (lab_light_integrable P hu)).symm) (integral_re (lab_double_integrable P hu)).symm

def testCharge (P : LabPoint) (u v : LabCharge) :=
  (∫ q, diagMixed P u v q) + 1/(2*π^2)*((∫ x, testMixed P heavySwap u v x) +
    (∫ x, testMixed P lightSwap u v x) - (∫ x, testMixed P bothSwap u v x))

theorem test_charge_diff (P : LabPoint) (hu : Initial u) (hv : Initial v) (hr : SiteBounded R v) :
    labT P (u-v) = labT P u + labT P v - 2*testCharge P u v := by
  unfold labT testCharge
  rw [diag_test_diff P hu hv hr,cross_real_parts P (initial_sub hu hv),cross_real_parts P hu,
    cross_real_parts P hv,
    test_mixed_diff P perm_heavy hu hv hr (lab_heavy_integrable P hu) (lab_heavy_integrable P hv),
    test_mixed_diff P perm_light hu hv hr (lab_light_integrable P hu) (lab_light_integrable P hv),
    test_mixed_diff P perm_both hu hv hr (lab_double_integrable P hu) (lab_double_integrable P hv)]
  ring

lemma sq_dom_zero {f g : ℕ → ℝ} {C : ℝ}
    (h : ∀ n, ‖f n‖^2 ≤ g n*C) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hm := (hg.mul_const C).sqrt
  rw [zero_mul,Real.sqrt_zero] at hm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun n => norm_nonneg _)
  intro n
  exact (Real.sqrt_sq (norm_nonneg (f n))).symm.le.trans (Real.sqrt_le_sqrt (h n))

theorem test_charge_limit_bare (P : LabPoint) {w : ℕ → Site → ℂ}
    (hm : ∀ n, Measurable (w n)) (hw : ∀ n, Integrable (fun q => ‖w n q‖^2))
    (hv : Initial v) (hr : SiteBounded R v)
    (hl : Tendsto (fun n => massNorm (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => testCharge P (w n) v) atTop (𝓝 0) := by
  have hd := sq_dom_zero (fun n => (diag_test_bare P (hm n) (hw n) hv hr).2) hl
  have hx {τ} (hs : LabPermutation τ) :=
    sq_dom_zero (fun n => (test_mixed_bare P hs (hm n) (hw n) hv hr).2) hl
  simpa only [testCharge,add_zero,sub_zero,mul_zero] using
    hd.add (((hx perm_heavy |>.add (hx perm_light)).sub (hx perm_both)).const_mul (1/(2*π^2)))

theorem test_charge_limit (P : LabPoint) {w : ℕ → Site → ℂ}
    (hw : ∀ n, Initial (w n)) (hv : Initial v) (hr : SiteBounded R v)
    (hl : Tendsto (fun n => massNorm (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => testCharge P (w n) v) atTop (𝓝 0) :=
  test_charge_limit_bare P (fun n => (hw n).measurable) (fun n => initial_L2 (hw n)) hv hr hl

end
end Stability
