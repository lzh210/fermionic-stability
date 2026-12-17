import Stability.TrioCollapse
import Stability.MSForm

/-! Correggi, Dell'Antonio, Finco, Michelangeli and Teta,
arXiv:1201.5740, equations (2.7)–(2.15) with N = 2, after separating
the center of mass. The positive mass parameter m and positive shift μ
are stored in MSPoint. Here μ is the paper's λ and γ is its α. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def cdfH (Q : MSPoint) (p : Pair3) := ‖p.1‖^2 + ‖p.2‖^2 + 2/(Q.m+1)*⟪p.1,p.2⟫
def cdfG (Q : MSPoint) (p : Pair3) := 1/(cdfH Q p+Q.μ)
def cdfL (Q : MSPoint) (x : Momentum) :=
  2*π^2 * √(Q.m*(Q.m+2)/(Q.m+1)^2 * ‖x‖^2 + Q.μ)
def cdfPotential (Q : MSPoint) (ξ : Vector3) (p : Pair3) := cdfG Q p • (ξ p.2 - ξ p.1)
def cdfRegular (Q : MSPoint) (ψ : TrioWave) (ξ : Vector3) := ψ - cdfPotential Q ξ
def trioWaveWeight (p : Pair3) := 1+‖p.1‖^2+‖p.2‖^2
def TrioAEFermionic (ψ : TrioWave) := ∀ᵐ p, ψ p.swap = -ψ p

structure CDFDomain (Q : MSPoint) (ψ : TrioWave) (ξ : Vector3) : Prop where
  fermionic : TrioAEFermionic ψ
  measurable : Measurable ψ
  finite : Integrable (fun p => ‖ψ p‖^2)
  charge : Measurable ξ
  weighted : Integrable (fun x => √(1+‖x‖^2)*‖ξ x‖^2)
  regular : Integrable (fun p => trioWaveWeight p * ‖cdfRegular Q ψ ξ p‖^2)

def cdfDiag (Q : MSPoint) (γ : ℝ) (ξ : Vector3) :=
  ∫ x, ‖ξ x‖^2 * (γ + cdfL Q x)
def cdfEntry (Q : MSPoint) (ξ : Vector3) (p : Pair3) : ℂ :=
  cdfG Q p • (conj (ξ p.1) * ξ p.2)
def cdfOff (Q : MSPoint) (ξ : Vector3) : ℂ := ∫ p, cdfEntry Q ξ p
def cdfForm (Q : MSPoint) (γ : ℝ) (ψ : TrioWave) (ξ : Vector3) :=
  (∫ p, cdfH Q p * ‖cdfRegular Q ψ ξ p‖^2) + Q.μ*massNorm (cdfRegular Q ψ ξ) -
    Q.μ*massNorm ψ + 2*(cdfDiag Q γ ξ+(cdfOff Q ξ).re)

def CDFBound (Q : MSPoint) (γ C : ℝ) : Prop :=
  ∀ ψ ξ, CDFDomain Q ψ ξ → C*massNorm ψ ≤ cdfForm Q γ ψ ξ
def CDFStable (Q : MSPoint) (γ : ℝ) : Prop := ∃ C, CDFBound Q γ C
def CDFUnbounded (Q : MSPoint) (γ : ℝ) : Prop :=
  ∀ target : ℝ, ∃ ψ ξ, CDFDomain Q ψ ξ ∧ massNorm ψ = 1 ∧ cdfForm Q γ ψ ξ < target

def cdfPoint (Q : MSPoint) := withShift (msLab Q) Q.μ Q.shift

lemma cdf_mass_ratio (Q : MSPoint) : (cdfPoint Q).a/(1-(cdfPoint Q).a) = 1/Q.m :=
  ms_lab_ratio Q

lemma cdf_kinetic (Q : MSPoint) (p : Pair3) :
    cdfH Q p = trimerKinetic (cdfPoint Q).a p.1 p.2 := by
  simp only [cdfH,trimerKinetic,cdfPoint,withShift,msLab,add_comm Q.m 1]
  ring

lemma cdf_resolvent (Q : MSPoint) (p : Pair3) :
    cdfG Q p = 1/trioEnergy (cdfPoint Q).a (cdfPoint Q).μ p := by
  rw [cdfG,cdf_kinetic]
  rfl

lemma cdf_length (Q : MSPoint) (x : Momentum) :
    cdfL Q x = 2*π^2*singleD (cdfPoint Q).a (cdfPoint Q).μ x := by
  have hp := Q.mass
  have he : Q.m*(Q.m+2)/(Q.m+1)^2 = 1-(cdfPoint Q).a^2 := by
    simp only [cdfPoint,withShift,msLab,add_comm Q.m 1]
    field_simp
    ring
  rw [cdfL,he]
  rfl

lemma cdf_singular (Q : MSPoint) (ξ : Vector3) :
    cdfPotential Q ξ = trioSingular (cdfPoint Q) ξ := by
  funext p
  rw [cdfPotential,cdf_resolvent]
  rfl

lemma cdf_regular (Q : MSPoint) (ψ : TrioWave) (ξ : Vector3) :
    cdfRegular Q ψ ξ = trioRegular (cdfPoint Q) ψ ξ := by
  rw [cdfRegular,cdf_singular]
  rfl

lemma cdf_entry_scaled (Q : MSPoint) (ξ : Vector3) :
    cdfEntry Q ξ = (2*π^2:ℝ) •
      kernelForm (physicalSingle (cdfPoint Q).a (cdfPoint Q).μ) ξ := by
  funext p
  have hr := trio_energy_pos (cdfPoint Q) p
  have he : 1/trioEnergy (cdfPoint Q).a (cdfPoint Q).μ p =
      2*π^2*physicalSingle (cdfPoint Q).a (cdfPoint Q).μ p := by
    rw [physical_single_formula]
    field_simp
  rw [cdfEntry,cdf_resolvent,he,Pi.smul_apply,kernelForm]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem cdf_off_real (Q : MSPoint) (ξ : Vector3) : (cdfOff Q ξ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [cdfOff,← integral_conj,Measure.volume_eq_prod]
  refine Eq.trans ?_ (integral_prod_swap (cdfEntry Q ξ))
  apply integral_congr_ae
  filter_upwards with p
  simp only [cdfEntry,cdf_resolvent,trio_energy_swap,Complex.real_smul,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply,Prod.fst_swap,Prod.snd_swap]
  ring

theorem cdf_off_scaled (Q : MSPoint) (ξ : Vector3) :
    (cdfOff Q ξ).re = 2*π^2*physicalValue (cdfPoint Q).a (cdfPoint Q).μ ξ := by
  simp only [cdfOff,cdf_entry_scaled,Pi.smul_apply,integral_smul,Complex.smul_re,smul_eq_mul,
    physicalValue,formValue,Measure.volume_eq_prod]

end
end Stability

