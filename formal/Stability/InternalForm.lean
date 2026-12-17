import Stability.JacobiLab
import Stability.StableInterval

/-! Internal charge form at fixed total momentum. A single exchange
takes the unaffected spectator first. The physical charge always takes
the heavy spectator first. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

def internalDiagonal (b σ : ℝ) (u : Charge) (q : Momentum × Momentum) :=
  internalD b σ q*‖u q‖^2

def singleJoint (a σ : ℝ) (u : Charge) (q : ExchangeDomain) :=
  1/(2*π^2*(kinetic a q.1 q.2.1 q.2.2+σ)) *
    (conj (u (q.1,q.2.1)) * u (q.1,q.2.2)).re

def doubleJoint (a σ : ℝ) (u : Charge) (q : ExchangeDomain) :=
  1/(2*π^2*(kinetic a q.1 q.2.1 q.2.2+σ)) *
    (conj (u (q.2.1,q.1)) * u (q.2.2,-(q.2.1+q.1+q.2.2))).re

def singleInternal (a σ : ℝ) (u : Charge) := ∫ q, singleJoint a σ u q
def doubleInternal (a σ : ℝ) (u : Charge) := ∫ q, doubleJoint a σ u q
def internalForm (a σ : ℝ) (u : Charge) :=
  (∫ q, internalDiagonal (1-a) σ u q) +
  singleInternal a σ (u ∘ Prod.swap) + singleInternal (1-a) σ u - doubleInternal a σ u

def InternalLower (a : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ u : Momentum × Momentum → ℂ, Measurable u →
    Integrable (internalDiagonal (1-a) σ u) → √σ/50 * massNorm u ≤ internalForm a σ u

def labEntry (P : LabPoint) (T : Lab → Lab) (u : LabCharge) (x : Lab) :=
  1/(2*π^2)*(labTerm P T u x).re

lemma lab_entry_integrable {P : LabPoint} {T : Lab → Lab} {u : LabCharge}
    (hi : Integrable (labTerm P T u)) : Integrable (labEntry P T u) := hi.re.const_mul _

lemma lab_expanded_T (P : LabPoint) {u : Site → ℂ} (hu : Initial u) :
    labT P u = (∫ q, labDiag P u q) + (∫ x, labEntry P heavySwap u x) +
      (∫ x, labEntry P lightSwap u x) - (∫ x, labEntry P bothSwap u x) := by
  have hh : Integrable (fun x => (labTerm P heavySwap u x).re) := (lab_heavy_integrable P hu).re
  have hl : Integrable (fun x => (labTerm P lightSwap u x).re) := (lab_light_integrable P hu).re
  have hd : Integrable (fun x => (labTerm P bothSwap u x).re) := (lab_double_integrable P hu).re
  simp only [labT,lab_cross_expansion,Complex.sub_re,Complex.add_re,labEntry,integral_const_mul]
  rw [integral_sub (f:=fun x => (labTerm P heavySwap u x).re+(labTerm P lightSwap u x).re) (hh.add hl) hd]
  rw [integral_add hh hl]
  ring

lemma center_single_joint (P : LabPoint) (u : LabCharge) (K : Momentum)
    (q : ExchangeDomain) :
    labEntry P heavySwap u (centerLab P.a (K,q)) =
      singleJoint P.a (centerShift P K) (centerCharge P.a u K ∘ Prod.swap) q := by
  rcases q with ⟨k,p,t⟩
  simp only [labEntry,labTerm,center_contact_site,center_lab_energy,center_heavy_site,
    singleJoint,Function.comp_apply,Prod.swap,centerCharge,Complex.smul_re,smul_eq_mul,
    div_eq_mul_inv,mul_inv_rev]
  ring

lemma center_double_joint (P : LabPoint) (u : LabCharge) (K : Momentum)
    (q : ExchangeDomain) :
    labEntry P bothSwap u (centerLab P.a (K,q)) =
      doubleJoint P.a (centerShift P K) (centerCharge P.a u K) q := by
  rcases q with ⟨k,p,t⟩
  simp only [labEntry,labTerm,center_contact_site,center_lab_energy,center_double_site,
    doubleJoint,centerCharge,Complex.smul_re,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

lemma center_light_joint (P : LabPoint) (u : LabCharge) (K : Momentum)
    (q : ExchangeDomain) :
    labEntry P lightSwap u (exchangeSpecies (centerLab (reciprocal P).a (K,q))) =
      singleJoint (1-P.a) (centerShift P K) (centerCharge P.a u K) q := by
  have hh (x : Lab) :
      labEntry P lightSwap u (exchangeSpecies x) =
        labEntry (reciprocal P) heavySwap (u ∘ siteSpecies) x := by
    have he := reciprocal_lab_energy P (exchangeSpecies x)
    change labEnergy (reciprocal P) x = _ at he
    have hs (y : Lab) : site (exchangeSpecies y) = siteSpecies (site y) := by
      simp only [exchangeSpecies,site,siteSpecies,Prod.swap,add_comm y.2.1 y.1.1]
    simp only [labEntry,labTerm,he,hs,
      show lightSwap (exchangeSpecies x) = exchangeSpecies (heavySwap x) from rfl,
      Function.comp_apply]
  rw [hh,center_single_joint,center_shift_reciprocal]
  have he : centerCharge (reciprocal P).a (u ∘ siteSpecies) K ∘ Prod.swap =
      centerCharge P.a u K := by
    funext p
    rcases p with ⟨p,k⟩
    exact congrArg u (center_site_flip P.a K k p)
  rw [he]
  rfl

end
end Stability
