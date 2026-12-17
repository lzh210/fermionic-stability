import Stability.ChargeDomain

/-! A direct absolute bound for the three laboratory exchanges. The
double exchange has either spectator bound. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def reciprocal (P : LabPoint) : LabPoint :=
  ⟨1-P.a,P.μ,sub_pos.mpr P.small,sub_lt_self _ P.pos,P.shift⟩

def labTerm (P : LabPoint) (σ : Lab → Lab) (u : LabCharge) (x : Lab) : ℂ :=
  (1/labEnergy P x : ℝ) • (conj (u (site x)) * u (site (σ x)))

lemma term_abs_scalar {s t e b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hb : 0 < b) (he : b*(s^2+t^2) ≤ e) (u v : ℂ) :
    ‖(1/e : ℝ) • (conj u * v)‖ ≤ (1/b)*
      ((‖u‖^2*t^2*(1/((s^2+0^2)*(s^2+t^2)))+
        ‖v‖^2*s^2*(1/((t^2+0^2)*(t^2+s^2))))/2) := by
  have hp : 0 < e := (show 0 < b*(s^2+t^2) by positivity).trans_le he
  rw [norm_smul,norm_mul,Complex.norm_conj,Real.norm_of_nonneg (by positivity : 0 ≤ 1/e)]
  apply (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity : 0 < b*(s^2+t^2)) he)
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))).trans
  rw [add_comm (t^2) (s^2)]
  norm_num only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
  field_simp
  nlinarith [sq_nonneg (‖u‖*t^2-‖v‖*s^2)]

lemma lab_heavy_ae : ∀ᵐ x : Lab, 0 < ‖x.1.1‖ ∧ 0 < ‖x.1.2‖ := by
  have he : ∀ᵐ y : Momentum × Momentum, 0 < ‖y.1‖ ∧ 0 < ‖y.2‖ := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero,
      Measure.quasiMeasurePreserving_snd.ae momentum_ne_zero] with y h₁ h₂
    exact ⟨norm_pos_iff.mpr h₁,norm_pos_iff.mpr h₂⟩
  exact Measure.quasiMeasurePreserving_fst.ae he

theorem lab_term_heavy_bound (P : LabPoint) {σ : Lab → Lab}
    (hp : MeasurePreserving σ volume volume) (hs : Function.Involutive σ)
    (ht : ∀ x, (σ x).1 = x.1.swap) {u : Site → ℂ} (hu : Initial u) :
    Integrable (labTerm P σ u) ∧
    (∫ x, ‖labTerm P σ u x‖) ≤ 2*π^2/(1-P.a)*∫ q, ‖q.2.1‖*‖u q‖^2 := by
  obtain ⟨hi,hv⟩ := barrier_integrable hu
  have hj : Integrable (fun x => labBarrier u (σ x)) :=
    hp.integrable_comp_of_integrable hi
  let A := fun x => 1/(1-P.a)*((labBarrier u x+labBarrier u (σ x))/2)
  have ha : Integrable A := ((hi.add hj).div_const _).const_mul _
  have hle : ∀ᵐ x, ‖labTerm P σ u x‖ ≤ A x := by
    filter_upwards [lab_heavy_ae] with x hx
    have hb := sub_pos.mpr P.small
    have he : (1-P.a)*(‖x.1.1‖^2+‖x.1.2‖^2) ≤ labEnergy P x := by
      have := P.pos
      have := P.shift
      unfold labEnergy
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    unfold A labTerm labBarrier resolventProduct
    rw [ht]
    exact term_abs_scalar hx.1 hx.2 hb he _ _
  have hm := hu.measurable
  have hσ := hp.measurable
  have hI : Integrable (labTerm P σ u) := by
    apply ha.mono' _ hle
    apply Measurable.aestronglyMeasurable
    unfold labTerm labEnergy site
    fun_prop
  refine ⟨hI,(integral_mono_ae hI.norm ha hle).trans_eq ?_⟩
  unfold A
  rw [integral_const_mul,integral_div,integral_add hi hj,
    hp.integral_comp (involution_embedding hp.measurable hs) (labBarrier u),hv]
  ring

lemma lab_heavy_integrable (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Integrable (labTerm P heavySwap u) :=
  (lab_term_heavy_bound P preserving_heavy (fun _ => rfl) (fun _ => rfl) hu).1

lemma lab_double_integrable (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Integrable (labTerm P bothSwap u) :=
  (lab_term_heavy_bound P preserving_both (fun _ => rfl) (fun _ => rfl) hu).1

lemma reciprocal_lab_energy (P : LabPoint) (x : Lab) :
    labEnergy (reciprocal P) (exchangeSpecies x) = labEnergy P x := by
  dsimp [labEnergy,reciprocal,exchangeSpecies]
  ring

lemma reciprocal_lab_site (x : Lab) : siteSpecies (site (exchangeSpecies x)) = site x := by
  dsimp [exchangeSpecies,siteSpecies,site]
  rw [add_comm x.2.1 x.1.1]

lemma lab_light_integrable (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Integrable (labTerm P lightSwap u) := by
  have hi := lab_heavy_integrable (reciprocal P) (initial_species hu)
  apply (preserving_species.integrable_comp_of_integrable hi).congr
  filter_upwards with x
  simp only [Function.comp_apply,labTerm,reciprocal_lab_energy,reciprocal_lab_site,
    show heavySwap (exchangeSpecies x) = exchangeSpecies (lightSwap x) from rfl]

lemma lab_cross_expansion (P : LabPoint) (u : Site → ℂ) :
    labCross P u = fun x => (labTerm P heavySwap u x + labTerm P lightSwap u x -
      labTerm P bothSwap u x).re := by
  funext x
  simp only [labCross,labTerm,mul_sub,mul_add,Complex.add_re,Complex.sub_re,
    Complex.smul_re,smul_eq_mul]

theorem lab_cross_integrable (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    Integrable (labCross P u) := by
  rw [lab_cross_expansion]
  exact ((lab_heavy_integrable P hu |>.add (lab_light_integrable P hu)).sub
    (lab_double_integrable P hu)).re

end
end Stability
