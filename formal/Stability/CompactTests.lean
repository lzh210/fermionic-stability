import Stability.ChargeCutoff

/-! Testing a charge against bounded momentum support in the second slot.
The left factor needs only the bare L² norm. For any of the three exchanges,
one of the two incident momenta lies in the cutoff ball. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def incidentBall (R : ℝ) := (Metric.ball (0 : Momentum) R).indicator (fun _ => (1:ℝ))

def incidentFirst (R : ℝ) (u : LabCharge) (x : Lab) := ‖u (site x)‖^2*incidentBall R x.1.1
def incidentBoth (R : ℝ) (u : LabCharge) (x : Lab) :=
  ‖u (site x)‖^2*(incidentBall R x.1.1 + incidentBall R x.2.1)

lemma incident_nonneg (R : ℝ) (p : Momentum) : 0 ≤ incidentBall R p :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma incident_one {R : ℝ} {p : Momentum} (h : ‖p‖ < R) : incidentBall R p = 1 :=
  Set.indicator_of_mem (by simpa only [Metric.mem_ball,dist_zero_right] using h :
    p ∈ Metric.ball (0 : Momentum) R) _

lemma incident_integrable (R : ℝ) : Integrable (incidentBall R) := by
  rw [incidentBall,integrable_indicator_iff measurableSet_ball]
  exact integrableOn_const measure_ball_lt_top.ne

lemma incident_first_integral (R : ℝ) {u : Site → ℂ}
    (hu : Integrable (fun q => ‖u q‖^2)) :
    Integrable (incidentFirst R u) ∧
    (∫ x, incidentFirst R u x) = massNorm u * ∫ p, incidentBall R p := by
  have he : incidentFirst R u ∘ labMap =
      fun z : Site × Momentum => ‖u z.1‖^2*incidentBall R z.2 := by
    funext z
    rw [Function.comp_apply,incidentFirst,lab_map_site]
    rfl
  constructor
  · rw [← preserving_lab_map.integrable_comp_emb labMap.measurableEmbedding,he]
    exact hu.mul_prod (incident_integrable R)
  rw [← preserving_lab_map.integral_comp' (incidentFirst R u)]
  change (∫ z, (incidentFirst R u ∘ labMap) z) = _
  rw [he,Measure.volume_eq_prod Site Momentum]
  exact integral_prod_mul (fun q => ‖u q‖^2) (incidentBall R)

lemma incident_both_integral (R : ℝ) {u : Site → ℂ}
    (hu : Integrable (fun q => ‖u q‖^2)) :
    Integrable (incidentBoth R u) ∧
    (∫ x, incidentBoth R u x) = massNorm u * (2*∫ p, incidentBall R p) := by
  have he : incidentBoth R u =
      incidentFirst R u + (incidentFirst R (u ∘ siteSpecies) ∘ exchangeSpecies) := by
    funext x
    simp only [incidentBoth,incidentFirst,Pi.add_apply,Function.comp_apply,reciprocal_lab_site,
      mul_add]
    rfl
  obtain ⟨hi,hv⟩ := incident_first_integral R hu
  have hu' : Integrable (fun q => ‖(u ∘ siteSpecies) q‖^2) :=
    preserving_site_species.integrable_comp_of_integrable hu
  obtain ⟨hj,hw⟩ := incident_first_integral R hu'
  have hk := preserving_species.integrable_comp_of_integrable hj
  rw [he]
  refine ⟨hi.add hk,?_⟩
  have hw' : (∫ x, (incidentFirst R (u ∘ siteSpecies) ∘ exchangeSpecies) x) =
      ∫ x, incidentFirst R (u ∘ siteSpecies) x :=
    preserving_species.integral_comp
      (involution_embedding preserving_species.measurable (fun _ => rfl)) _
  rw [integral_add' hi hk,hv,hw',hw,species_norm]
  ring

structure LabPermutation (σ : Lab → Lab) : Prop where
  preserving : MeasurePreserving σ volume volume
  involutive : Function.Involutive σ
  energy : ∀ P x, labEnergy P (σ x) = labEnergy P x
  moved : ∀ x, (σ x).1.2 = x.1.1 ∨ (σ x).2.2 = x.2.1

lemma perm_heavy : LabPermutation heavySwap :=
  ⟨preserving_heavy,fun _ => rfl,lab_heavy,fun _ => Or.inl rfl⟩
lemma perm_light : LabPermutation lightSwap :=
  ⟨preserving_light,fun _ => rfl,lab_light,fun _ => Or.inr rfl⟩
lemma perm_both : LabPermutation bothSwap :=
  ⟨preserving_both,fun _ => rfl,lab_both,fun _ => Or.inl rfl⟩

def testMixed (P : LabPoint) (σ : Lab → Lab) (u v : LabCharge) (x : Lab) :=
  1/labEnergy P x * (conj (u (site x)) * v (site (σ x))).re

variable {u v : Site → ℂ} {P : LabPoint} {σ : Lab → Lab} {R : ℝ}

lemma incident_cover (hs : LabPermutation σ) (hv : SiteBounded R v)
    {x : Lab} (hx : v (site (σ x)) ≠ 0) :
    1 ≤ incidentBall R x.1.1 + incidentBall R x.2.1 := by
  have h := hv _ hx
  have hb := (initial_weight_lower (site (σ x))).2
  rcases hs.moved x with h₁|h₂
  · have hh : ‖(σ x).1.2‖ < R := hb.1.trans_lt h
    rw [h₁] at hh
    rw [incident_one hh]
    exact le_add_of_nonneg_right (incident_nonneg _ _)
  have hh : ‖(σ x).2.2‖ < R := hb.2.trans_lt h
  rw [h₂] at hh
  rw [incident_one hh]
  exact le_add_of_nonneg_left (incident_nonneg _ _)

lemma test_mixed_bare (P : LabPoint) (hs : LabPermutation σ)
    (hm : Measurable u) (hu : Integrable (fun q => ‖u q‖^2))
    (hv : Initial v) (hr : SiteBounded R v) :
    Integrable (testMixed P σ u v) ∧
    ‖∫ x, testMixed P σ u v x‖^2 ≤
      massNorm u * ((2*∫ p, incidentBall R p) * ∫ x, contactNorm P v x) := by
  obtain ⟨hi,he⟩ := incident_both_integral R hu
  have hj := (contact_norm_integral P hv.measurable (initial_L2 hv)).1
  have hk := hs.preserving.integrable_comp_of_integrable hj
  rw [← mul_assoc,← he,← hs.preserving.integral_comp
    (involution_embedding hs.preserving.measurable hs.involutive) (contactNorm P v)]
  apply integral_quadratic _ hi hk
  · filter_upwards with x
    have hn : 0 ≤ incidentBoth R u x :=
      mul_nonneg (sq_nonneg _) (add_nonneg (incident_nonneg _ _) (incident_nonneg _ _))
    have hm : 0 ≤ contactNorm P v (σ x) := div_nonneg (sq_nonneg _) (sq_nonneg _)
    refine ⟨hn,hm,?_⟩
    by_cases hx : v (site (σ x)) = 0
    · simpa only [testMixed,hx,mul_zero,Complex.zero_re,norm_zero,zero_pow,ne_eq,
        OfNat.ofNat_ne_zero,not_false_eq_true,Function.comp_apply] using mul_nonneg hn hm
    have ht : ‖u (site x)‖^2 ≤ incidentBoth R u x :=
      le_mul_of_one_le_right (sq_nonneg _) (incident_cover hs hr hx)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht hm)
    rw [testMixed,Real.norm_eq_abs,sq_abs,mul_pow,Function.comp_apply,contactNorm,hs.energy]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
      (conj (u (site x)) * v (site (σ x)))) 2
    rw [sq_abs,norm_mul,Complex.norm_conj,mul_pow] at hh
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  have := hv.measurable
  have := hs.preserving.measurable
  apply Measurable.aestronglyMeasurable
  unfold testMixed labEnergy site
  fun_prop

lemma test_mixed_bound (P : LabPoint) (hs : LabPermutation σ) (hu : Initial u)
    (hv : Initial v) (hr : SiteBounded R v) :
    Integrable (testMixed P σ u v) ∧
    ‖∫ x, testMixed P σ u v x‖^2 ≤
      massNorm u * ((2*∫ p, incidentBall R p) * ∫ x, contactNorm P v x) :=
  test_mixed_bare P hs hu.measurable (initial_L2 hu) hv hr

end
end Stability
