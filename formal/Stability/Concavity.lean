import Stability.LaboratoryGap

/-! Exact positive formula for the concavity deficit of the full
laboratory charge form. This includes the spectral shift identity. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 800000

lemma contacts_heavy (u : LabCharge) (x : Lab) :
    contacts u (heavySwap x) = -contacts u x := by
  change u (site (heavySwap x)) - u (site x) - u (site (bothSwap x)) +
     u (site (lightSwap x)) = -contacts u x
  unfold contacts
  abel

lemma contacts_light (u : LabCharge) (x : Lab) :
    contacts u (lightSwap x) = -contacts u x := by
  change u (site (lightSwap x)) - u (site (bothSwap x)) - u (site x) +
     u (site (heavySwap x)) = -contacts u x
  unfold contacts
  abel

lemma contacts_both (u : LabCharge) (x : Lab) :
    contacts u (bothSwap x) = contacts u x := by
  rw [bothSwap,contacts_heavy,contacts_light,neg_neg]

def orbitSum (f : Lab → ℝ) (x : Lab) :=
  f x + f (heavySwap x) + f (lightSwap x) + f (bothSwap x)

lemma orbit_integral {f : Lab → ℝ} (hi : Integrable f) :
    Integrable (orbitSum f) ∧ (∫ x, orbitSum f x) = 4*∫ x, f x := by
  have hh : Integrable (fun x => f (heavySwap x)) :=
    preserving_heavy.integrable_comp_of_integrable hi
  have hl : Integrable (fun x => f (lightSwap x)) :=
    preserving_light.integrable_comp_of_integrable hi
  have hb : Integrable (fun x => f (bothSwap x)) :=
    preserving_both.integrable_comp_of_integrable hi
  have ha : Integrable (fun x => f x + f (heavySwap x)) := hi.add hh
  have hc : Integrable (fun x => f x + f (heavySwap x)+f (lightSwap x)) := ha.add hl
  refine ⟨hc.add hb,?_⟩
  unfold orbitSum
  rw [integral_add hc hb,integral_add ha hl,integral_add hi hh,
    preserving_heavy.integral_comp map_heavy_embedding f,
    preserving_light.integral_comp map_light_embedding f,
    preserving_both.integral_comp map_both_embedding f]
  ring

def contactTerm (K : Lab → ℝ) (u : LabCharge) (x : Lab) :=
  K x * (conj (u (site x)) * contacts u x).re

lemma norm_square_re (u : ℂ) : (conj u * u).re = ‖u‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re]

theorem orbit_square {K : Lab → ℝ} (h : ∀ x, K (heavySwap x) = K x)
    (l : ∀ x, K (lightSwap x) = K x) (u : LabCharge) :
    orbitSum (contactTerm K u) = fun x => K x * ‖contacts u x‖^2 := by
  funext x
  have hb : K (bothSwap x) = K x := (h _).trans (l _)
  unfold orbitSum contactTerm
  rw [h,l,hb,contacts_heavy,contacts_light,contacts_both,← norm_square_re]
  simp only [contacts,map_sub,map_add,sub_mul,add_mul,mul_neg,Complex.add_re,Complex.sub_re,
    Complex.neg_re]
  ring

variable {P Q R : LabPoint} {θ : ℝ}

lemma contact_term_identity (θ : ℝ) (P Q R : LabPoint) (u : LabCharge) :
    contactTerm (labGap θ P Q R) u = fun x => labDiagGap θ P Q R u x -
      affineGap θ (labCross P u x) (labCross Q u x) (labCross R u x) := by
  funext x
  unfold contactTerm contacts labGap labDiagGap labCross
  simp only [labGap,affineGap,mul_sub,mul_add,Complex.sub_re,Complex.add_re,norm_square_re]
  ring

theorem laboratory_jensen (h : LabMix θ P Q R) {u : Site → ℂ} (hu : Initial u) :
    Integrable (fun x => labGap θ P Q R x * ‖contacts u x‖^2) ∧
    (∫ x, labGap θ P Q R x * ‖contacts u x‖^2) =
      8*π^2*(labT R u - (θ*labT P u + (1-θ)*labT Q u)) := by
  obtain ⟨hi,hD⟩ := lab_diag_gap_identity h hu
  obtain ⟨hj,hC⟩ := affine_gap_integral (lab_cross_integrable P hu) (lab_cross_integrable Q hu)
    (lab_cross_integrable R hu) θ
  have ha : Integrable (contactTerm (labGap θ P Q R) u) := by
    rw [contact_term_identity]
    exact hi.sub hj
  have hh : ∀ x, labGap θ P Q R (heavySwap x) = labGap θ P Q R x := by
    simp [labGap,lab_heavy]
  have hl : ∀ x, labGap θ P Q R (lightSwap x) = labGap θ P Q R x := by
    simp [labGap,lab_light]
  rw [← orbit_square hh hl u]
  obtain ⟨hf,hg⟩ := orbit_integral ha
  refine ⟨hf,?_⟩
  rw [hg,contact_term_identity,integral_sub hi hj,hD,hC]
  unfold labT affineGap
  field_simp
  ring

theorem lab_concavity (h : LabMix θ P Q R) {u : Site → ℂ} (hu : Initial u) :
    θ*labT P u + (1-θ)*labT Q u ≤ labT R u := by
  have hh : 0 ≤ ∫ x, labGap θ P Q R x * ‖contacts u x‖^2 :=
    integral_nonneg (fun x => mul_nonneg (lab_gap_nonneg h x) (sq_nonneg _))
  rw [(laboratory_jensen h hu).2] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity : 0 < 8*π^2))

theorem laboratory_shift {P R : LabPoint} (ha : R.a = P.a) (hs : P.μ ≤ R.μ)
    {u : Site → ℂ} (hu : Initial u) :
    Integrable (fun x => (1/labEnergy P x - 1/labEnergy R x)*‖contacts u x‖^2) ∧
    (∫ x, (1/labEnergy P x - 1/labEnergy R x)*‖contacts u x‖^2) =
      8*π^2*(labT R u - labT P u) := by
  have h : LabMix 1 P P R :=
    ⟨by norm_num,by simpa,by simpa⟩
  simpa only [labGap,affineGap,one_mul,sub_self,zero_mul,add_zero] using laboratory_jensen h hu

end
end Stability
