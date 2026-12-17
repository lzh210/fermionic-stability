import Stability.Concavity

/-! Direct proof of uniqueness at L² charge regularity. On almost every
fiber of one contact, the other three contacts are square integrable in
the free momentum. A constant can have finite energy on such a fiber
only if it vanishes. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 800000

lemma square_four (a b c d : ℂ) :
    ‖a-b-c+d‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have hh : ‖a-b-c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ :=
    calc
      _ ≤ ‖a-b-c‖+‖d‖ := norm_add_le _ _
      _ ≤ ‖a-b‖+‖c‖+‖d‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hh).trans
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖c‖-‖d‖),
    sq_nonneg (‖a‖+‖b‖-(‖c‖+‖d‖))]

lemma charge_split_sq (u : LabCharge) (x : Lab) :
    ‖u (site x)‖^2 ≤ 4*(‖contacts u x‖^2 + ‖u (site (heavySwap x))‖^2 +
      ‖u (site (lightSwap x))‖^2 + ‖u (site (bothSwap x))‖^2) := by
  have hh := square_four (contacts u x) (-u (site (heavySwap x)))
    (-u (site (lightSwap x))) (-u (site (bothSwap x)))
  have he : contacts u x - -u (site (heavySwap x)) - -u (site (lightSwap x)) +
      -u (site (bothSwap x)) = u (site x) := by unfold contacts; abel
  rwa [he,norm_neg,norm_neg,norm_neg] at hh

def localWeight (p : Momentum) := resolventProduct 1 1 p

lemma local_weight_positive (p : Momentum) : 0 < localWeight p := by
  unfold localWeight resolventProduct
  positivity

lemma local_weight_integrable : Integrable localWeight :=
  (resolvent_integral zero_le_one zero_lt_one).1

lemma localize_contact {u : Site → ℂ} (hu : Integrable (fun q => ‖u q‖^2)) :
    Integrable (fun x : Lab => ‖u (site x)‖^2 * localWeight x.1.1) := by
  have he : MeasurePreserving labMap.symm volume volume :=
    preserving_lab_map.symm _
  exact he.integrable_comp_of_integrable (hu.mul_prod local_weight_integrable)

lemma localize_light_contact {u : Site → ℂ} (hu : Integrable (fun q => ‖u q‖^2)) :
    Integrable (fun x : Lab => ‖u (site x)‖^2 * localWeight x.2.1) := by
  have hv : Integrable (fun q => ‖(u ∘ siteSpecies) q‖^2) :=
    preserving_site_species.integrable_comp_of_integrable hu
  apply (preserving_species.integrable_comp_of_integrable (localize_contact hv)).congr
  filter_upwards with x
  simp only [Function.comp_apply,reciprocal_lab_site]
  rfl

lemma unweight_slices {f : Site × Momentum → ℝ} (w : Site → Momentum)
    (hi : Integrable (fun z : Site × Momentum => f z * localWeight (w z.1))) :
    ∀ᵐ q, Integrable (fun p => f (q,p)) := by
  rw [Measure.volume_eq_prod] at hi
  filter_upwards [hi.prod_right_ae] with q hq
  have hn := (local_weight_positive (w q)).ne'
  simpa only [mul_div_cancel_right₀ _ hn] using hq.div_const (localWeight (w q))

lemma contact_fibers {u : Site → ℂ} (hu : Integrable (fun q => ‖u q‖^2)) :
    ∀ᵐ q, Integrable (fun p => ‖u (site (heavySwap (labMap (q,p))))‖^2) ∧
      Integrable (fun p => ‖u (site (lightSwap (labMap (q,p))))‖^2) ∧
      Integrable (fun p => ‖u (site (bothSwap (labMap (q,p))))‖^2) := by
  have hH := localize_contact hu
  have hL := localize_light_contact hu
  apply Eventually.and
  · exact unweight_slices (f:=fun z => ‖u (site (heavySwap (labMap z)))‖^2)
      (fun q => q.2.1) ((preserving_heavy.comp preserving_lab_map).integrable_comp_of_integrable hH)
  apply Eventually.and
  · exact unweight_slices (f:=fun z => ‖u (site (lightSwap (labMap z)))‖^2)
      (fun q => q.2.2) ((preserving_light.comp preserving_lab_map).integrable_comp_of_integrable hL)
  · exact unweight_slices (f:=fun z => ‖u (site (bothSwap (labMap z)))‖^2)
      (fun q => q.2.1) ((preserving_both.comp preserving_lab_map).integrable_comp_of_integrable hH)

lemma resolvent_divergence {A : ℝ} (hA : 0 < A) :
    ¬ Integrable (fun p : Momentum => 1/(‖p‖^2+A^2)) := by
  intro hi
  let I := ∫ p : Momentum, 1/(‖p‖^2+A^2)
  let B := A+1+|I|/(2*π^2)
  have hp : 0 < B := by unfold B; positivity
  obtain ⟨hf,he⟩ := resolvent_difference hA.le hp
  have hI : 2*π^2*(B-A) ≤ I := by
    rw [← he]
    exact integral_mono hf hi fun p => sub_le_self _ (by positivity)
  have ht : 2*π^2*(B-A) = 2*π^2+|I| := by unfold B; field_simp; ring
  linarith [le_abs_self I,show 0 < 2*π^2 by positivity]

lemma lab_resolvent_divergence (P : LabPoint) (q : Site) :
    ¬ Integrable (fun p => 1/labEnergy P (labMap (q,p))) := by
  intro hi
  simp only [contact_kinetic] at hi
  apply resolvent_divergence (lab_D_positive P q)
  simpa only [add_sub_cancel_right] using hi.comp_add_right (P.a • q.1)


lemma lab_energy_lower (P : LabPoint) (x : Lab) : P.μ ≤ labEnergy P x := by
  have := P.pos
  have := sub_pos.mpr P.small
  unfold labEnergy
  exact le_add_of_nonneg_left (by positivity)

lemma split_weighted (P : LabPoint) (u : LabCharge) (x : Lab) :
    ‖u (site x)‖^2 / labEnergy P x ≤
    4*(‖contacts u x‖^2/labEnergy P x + (‖u (site (heavySwap x))‖^2 +
      ‖u (site (lightSwap x))‖^2 + ‖u (site (bothSwap x))‖^2)/P.μ) := by
  have hp := lab_energy_positive P x
  apply (div_le_div_of_nonneg_right (charge_split_sq u x) hp.le).trans
  rw [mul_div_assoc,add_assoc (‖contacts u x‖^2),add_assoc (‖contacts u x‖^2),add_div]
  gcongr
  · exact P.shift
  exact lab_energy_lower P x

theorem contact_uniqueness {P : LabPoint} {u : Site → ℂ}
    (hu : Integrable (fun q => ‖u q‖^2))
    (he : Integrable (fun x => ‖contacts u x‖^2/labEnergy P x)) :
    u =ᵐ[volume] 0 := by
  have hv : Integrable (fun z : Site × Momentum =>
      ‖contacts u (labMap z)‖^2/labEnergy P (labMap z)) (volume.prod volume) :=
    preserving_lab_map.integrable_comp_of_integrable he
  filter_upwards [contact_fibers hu,hv.prod_right_ae] with q hq hI
  change u q = 0
  by_contra hn
  have hm : Integrable (fun p => ‖u q‖^2/labEnergy P (labMap (q,p))) := by
    apply ((hI.add (((hq.1.add hq.2.1).add hq.2.2).div_const P.μ)).const_mul (4:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      simp only [contact_kinetic]
      fun_prop
    filter_upwards with p
    have hp := lab_energy_positive P (labMap (q,p))
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity :
      0 ≤ ‖u q‖^2/labEnergy P (labMap (q,p)))]
    simpa only [lab_map_site,Pi.add_apply] using split_weighted P u (labMap (q,p))
  apply lab_resolvent_divergence P q
  apply (hm.div_const (‖u q‖^2)).congr
  filter_upwards with p
  have hp := lab_energy_positive P (labMap (q,p))
  field_simp

end
end Stability
