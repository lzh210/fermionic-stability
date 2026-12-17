import Stability.Uniqueness

/-! The map from charges to the singular part. For square-integrable
charges its particle norm is bounded, and the singular part has finite
regular energy only at the zero charge. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 800000

abbrev Wave := Lab → ℂ

def massNorm {X : Type*} [MeasureSpace X] (u : X → ℂ) := ∫ x, ‖u x‖^2
def singularWave (P : LabPoint) (u : LabCharge) (x : Lab) :=
  (1/labEnergy P x : ℝ) • contacts u x

def regularEnergy (P : LabPoint) (ψ : Wave) (x : Lab) := labEnergy P x * ‖ψ x‖^2

def contactNorm (P : LabPoint) (u : LabCharge) (x : Lab) :=
  ‖u (site x)‖^2/(labEnergy P x)^2

lemma lab_D_shift (P : LabPoint) (q : Site) : √P.μ ≤ labD P q := by
  have := P.pos
  have := sub_pos.mpr P.small
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_left (by positivity)

lemma lab_contact_norm_slice (P : LabPoint) (u : LabCharge) (q : Site) :
    Integrable (fun p => contactNorm P u (labMap (q,p))) ∧
    (∫ p, contactNorm P u (labMap (q,p))) = π^2/labD P q*‖u q‖^2 := by
  have hp := lab_D_positive P q
  obtain ⟨hi,hv⟩ := resolvent_integral hp.le hp
  have he : (fun p => contactNorm P u (labMap (q,p))) =
      fun p => ‖u q‖^2*resolventProduct (labD P q) (labD P q) (p-P.a • q.1) := by
    funext p
    rw [contactNorm,lab_map_site,contact_kinetic,resolventProduct,sq (‖p-P.a • q.1‖^2+_)]
    ring
  rw [he]
  refine ⟨(hi.comp_sub_right _).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self,hv]
  field_simp
  norm_num

lemma contact_norm_integral (P : LabPoint) {u : Site → ℂ} (hm : Measurable u)
    (hu : Integrable (fun q => ‖u q‖^2)) :
    Integrable (contactNorm P u) ∧
    (∫ x, contactNorm P u x) ≤ π^2/√P.μ*massNorm u := by
  have hs : 0 < √P.μ := Real.sqrt_pos.mpr P.shift
  have hle : ∀ q, π^2/labD P q*‖u q‖^2 ≤ π^2/√P.μ*‖u q‖^2 :=
    fun q => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hs
      (lab_D_shift P q)) (sq_nonneg _)
  have hb := hu.const_mul (π^2/√P.μ)
  have hi : Integrable (fun q => π^2/labD P q*‖u q‖^2) := by
    apply hb.mono'
    · apply Measurable.aestronglyMeasurable
      unfold labD; fun_prop
    filter_upwards with q
    have := lab_D_positive P q
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ π^2/labD P q*‖u q‖^2)]
    exact hle q
  have hh : Integrable (fun z => contactNorm P u (labMap z)) (volume.prod volume) := by
    apply prod_nonneg_integrable (f:=fun q p => contactNorm P u (labMap (q,p)))
    · have h : Measurable (contactNorm P u) := by
        unfold contactNorm site labEnergy; fun_prop
      exact h.comp labMap.measurable
    · exact Eventually.of_forall fun q p => div_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact Eventually.of_forall fun q => (lab_contact_norm_slice P u q).1
    simp_rw [fun q => (lab_contact_norm_slice P u q).2]
    exact hi
  refine ⟨(preserving_lab_map.integrable_comp_emb labMap.measurableEmbedding).mp hh,?_⟩
  rw [← preserving_lab_map.integral_comp' (contactNorm P u),Measure.volume_eq_prod Site Momentum,
    integral_prod _ hh,massNorm,← integral_const_mul]
  simp_rw [fun q => (lab_contact_norm_slice P u q).2]
  exact integral_mono hi hb hle

lemma singular_measurable (P : LabPoint) {u : Site → ℂ} (hu : Measurable u) :
    Measurable (singularWave P u) := by
  have := preserving_heavy.measurable
  have := preserving_light.measurable
  have := preserving_both.measurable
  unfold singularWave contacts site labEnergy
  fun_prop

lemma singular_sq (P : LabPoint) (u : LabCharge) (x : Lab) :
    ‖singularWave P u x‖^2 = ‖contacts u x‖^2/(labEnergy P x)^2 := by
  have := lab_energy_positive P x
  rw [singularWave,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/labEnergy P x)]
  field_simp

lemma singular_regular (P : LabPoint) (u : LabCharge) (x : Lab) :
    regularEnergy P (singularWave P u) x = ‖contacts u x‖^2/labEnergy P x := by
  have := lab_energy_positive P x
  rw [regularEnergy,singular_sq]
  field_simp

theorem singular_bounded (P : LabPoint) {u : Site → ℂ} (hm : Measurable u)
    (hu : Integrable (fun q => ‖u q‖^2)) :
    Integrable (fun x => ‖singularWave P u x‖^2) ∧
    massNorm (singularWave P u) ≤ 16*π^2/√P.μ*massNorm u := by
  obtain ⟨hi,hv⟩ := contact_norm_integral P hm hu
  obtain ⟨hg,hf⟩ := orbit_integral hi
  have hle : ∀ x, ‖singularWave P u x‖^2 ≤ 4*orbitSum (contactNorm P u) x := by
    intro x
    rw [singular_sq]
    simp only [orbitSum,contactNorm,lab_heavy,lab_light,lab_both,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (square_four _ _ _ _) (sq_nonneg _)
  have hb := hg.const_mul 4
  have hI : Integrable (fun x => ‖singularWave P u x‖^2) := by
    apply hb.mono' (((singular_measurable P hm).norm.pow_const 2).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle x
  refine ⟨hI,(integral_mono hI hb hle).trans ?_⟩
  rw [integral_const_mul,hf]
  calc
    _ ≤ 4*(4*(π^2/√P.μ*massNorm u)) := by gcongr
    _ = _ := by ring

theorem singular_unique {P : LabPoint} {u : Site → ℂ} (hu : Integrable (fun q => ‖u q‖^2))
    (h : Integrable (regularEnergy P (singularWave P u))) : u =ᵐ[volume] 0 := by
  apply contact_uniqueness (P:=P) hu
  simpa only [← singular_regular] using h

end
end Stability
