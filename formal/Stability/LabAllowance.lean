import Stability.StableInterval

/-! Bounding light and double exchange by the light spectator norm.
This upper estimate is used only to prove instability. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 850000

def lightMoment (u : LabCharge) (q : Site) := ‖q.2.2‖*‖u q‖^2
def upperDensity (P : LabPoint) (u : LabCharge) (q : Site) :=
  (labD P q + 2/P.a*‖q.2.2‖)*‖u q‖^2
def heavyGain (P : LabPoint) (u : LabCharge) (x : Lab) :=
  -(labTerm P heavySwap u x).re

lemma light_moment_integrable {u : Site → ℂ} (hu : Initial u) :
    Integrable (lightMoment u) := by
  have hm := hu.measurable
  apply hu.finite.mono'
  · apply Measurable.aestronglyMeasurable
    unfold lightMoment
    fun_prop
  filter_upwards with q
  rw [lightMoment,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖q.2.2‖*‖u q‖^2)]
  exact mul_le_mul_of_nonneg_right (initial_weight_lower q).2.2 (sq_nonneg _)

lemma upper_density_eq (P : LabPoint) (u : LabCharge) :
    upperDensity P u = fun q => labDiag P u q + 2/P.a*lightMoment u q := by
  funext q
  rw [upperDensity,labDiag,lightMoment]
  ring

lemma upper_density_integrable (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Integrable (upperDensity P u) := by
  rw [upper_density_eq]
  exact (lab_diag_integrable P hu).add ((light_moment_integrable hu).const_mul _)

lemma heavy_gain_integrable (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Integrable (heavyGain P u) := (lab_heavy_integrable P hu).re.neg

lemma lab_term_light_bound (P : LabPoint) {σ τ : Lab → Lab}
    (hp : MeasurePreserving σ volume volume) (hs : Function.Involutive σ)
    (ht : ∀ x, (σ x).1 = x.1.swap)
    (he : ∀ x, σ (exchangeSpecies x) = exchangeSpecies (τ x)) {u : Site → ℂ} (hu : Initial u) :
    (∫ x, ‖labTerm P τ u x‖) ≤ 2*π^2/P.a*∫ q, lightMoment u q := by
  have hh := (lab_term_heavy_bound (reciprocal P) hp hs ht (initial_species hu)).2
  rw [← preserving_species.integral_comp
    (involution_embedding preserving_species.measurable (fun _ => rfl))
      (fun x => ‖labTerm (reciprocal P) σ (u ∘ siteSpecies) x‖),
    ← preserving_site_species.integral_comp
    (involution_embedding preserving_site_species.measurable (fun _ => rfl))
      (fun q => ‖q.2.1‖*‖(u ∘ siteSpecies) q‖^2)] at hh
  simp only [labTerm,Function.comp_apply,he,reciprocal_lab_energy,reciprocal_lab_site,
    show 1-(reciprocal P).a = P.a by dsimp [reciprocal]; ring] at hh
  exact hh

lemma upper_projection (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    labT P u ≤ (∫ q, upperDensity P u q) - 1/(2*π^2)*(∫ x, heavyGain P u x) := by
  have hi := lab_heavy_integrable P hu
  have hj := lab_light_integrable P hu
  have hk := lab_double_integrable P hu
  have h₁ := lab_term_light_bound P (τ:=lightSwap) preserving_heavy
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hu
  have h₂ := lab_term_light_bound P (τ:=bothSwap) preserving_both
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hu
  have hl := integral_mono hj.re hj.norm (fun x => Complex.re_le_norm (labTerm P lightSwap u x))
  have hd := integral_mono hk.re.neg hk.norm
    (fun x => (neg_le_abs _).trans (Complex.abs_re_le_norm (labTerm P bothSwap u x)))
  change (∫ x, -(labTerm P bothSwap u x).re) ≤ _ at hd
  rw [integral_neg] at hd
  have hpos : 0 < 1/(2*π^2) := by positivity
  have he : 1/(2*π^2)*(2*(2*π^2/P.a*∫ q, lightMoment u q)) =
      2/P.a*∫ q, lightMoment u q := by field_simp
  have hC : (∫ x, labCross P u x) ≤ (∫ x, (labTerm P heavySwap u x).re)+
      2*(2*π^2/P.a*∫ q, lightMoment u q) := by
    simp only [lab_cross_expansion,Complex.add_re,Complex.sub_re]
    rw [integral_sub (f:=fun x => (labTerm P heavySwap u x).re+(labTerm P lightSwap u x).re)
      (g:=fun x => (labTerm P bothSwap u x).re) (hi.re.add hj.re) hk.re,
      integral_add (f:=fun x => (labTerm P heavySwap u x).re)
        (g:=fun x => (labTerm P lightSwap u x).re) hi.re hj.re]
    change (∫ x, (labTerm P lightSwap u x).re) ≤ _ at hl
    linarith only [h₁,h₂,hl,hd]
  rw [labT,upper_density_eq,integral_add (lab_diag_integrable P hu)
    ((light_moment_integrable hu).const_mul _),integral_const_mul]
  unfold heavyGain
  rw [integral_neg]
  linarith only [he,mul_le_mul_of_nonneg_left hC hpos.le]

end
end Stability
