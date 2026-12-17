import Stability.Representatives

/-! Direct transcription of equations (2.1)–(2.9) of Moser and Seiringer
(arXiv:1801.07925). Their interaction parameter α is written γ to distinguish
it from the critical mass ratio. Arguments are in Fourier variables.
The factor b^(3/2) is written b * sqrt b. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

structure MSPoint where
  m : ℝ
  μ : ℝ
  mass : 0 < m
  shift : 0 < μ

def msH (Q : MSPoint) (x : Lab) :=
  ‖x.1.1‖^2+‖x.1.2‖^2+(‖x.2.1‖^2+‖x.2.2‖^2)/Q.m

def waveWeight (x : Lab) : ℝ :=
  1+‖x.1.1‖^2+‖x.1.2‖^2+‖x.2.1‖^2+‖x.2.2‖^2

structure MSDomain (φ : Wave) (ξ : LabCharge) : Prop where
  fermionic : AEFermionic φ
  measurable : Measurable φ
  regular : Integrable (fun x => waveWeight x*‖φ x‖^2)
  charge : Initial ξ

def ms11 (ξ : LabCharge) (x : Lab) := ξ (x.1.1+x.2.1,x.1.2,x.2.2)
def ms21 (ξ : LabCharge) (x : Lab) := ξ (x.1.2+x.2.1,x.1.1,x.2.2)
def ms12 (ξ : LabCharge) (x : Lab) := ξ (x.1.1+x.2.2,x.1.2,x.2.1)
def ms22 (ξ : LabCharge) (x : Lab) := ξ (x.1.2+x.2.2,x.1.1,x.2.1)

def msG (Q : MSPoint) (ξ : LabCharge) (x : Lab) :=
  (1/(msH Q x+Q.μ) : ℝ) • (ms11 ξ x-ms21 ξ x-ms12 ξ x+ms22 ξ x)

def msWave (Q : MSPoint) (φ : Wave) (ξ : LabCharge) := φ + msG Q ξ

def msB (Q : MSPoint) := Q.m/(Q.m+1)

def msD (Q : MSPoint) (q : Site) :=
  √(‖q.1‖^2/(1+Q.m)+‖q.2.1‖^2+‖q.2.2‖^2/Q.m+Q.μ)

def msPhi0 (Q : MSPoint) (ξ : LabCharge) :=
  2*π^2*(msB Q*√(msB Q))*∫ q, ‖ξ q‖^2*msD Q q

def msEntry (Q : MSPoint) (ξ : LabCharge) (w : Wave) (x : Lab) : ℂ :=
  (1/(msH Q x+Q.μ) : ℝ) • (conj (ms11 ξ x) * w x)

def msPhi1 (Q : MSPoint) (ξ : LabCharge) : ℂ := ∫ x, msEntry Q ξ (ms21 ξ) x
def msPhi2 (Q : MSPoint) (ξ : LabCharge) : ℂ := ∫ x, msEntry Q ξ (ms12 ξ) x
def msPhi3 (Q : MSPoint) (ξ : LabCharge) : ℂ := -(∫ x, msEntry Q ξ (ms22 ξ) x)

def msT (Q : MSPoint) (ξ : LabCharge) : ℝ :=
  msPhi0 Q ξ + (msPhi1 Q ξ + msPhi2 Q ξ + msPhi3 Q ξ).re

def msForm (Q : MSPoint) (γ : ℝ) (φ : Wave) (ξ : LabCharge) :=
  (∫ x, (msH Q x+Q.μ)*‖φ x‖^2) - Q.μ*massNorm (msWave Q φ ξ) +
    4*msT Q ξ + 4*γ*massNorm ξ

def MSBound (Q : MSPoint) (γ C : ℝ) : Prop :=
  ∀ φ ξ, MSDomain φ ξ → C*massNorm (msWave Q φ ξ) ≤ msForm Q γ φ ξ

def MSStable (Q : MSPoint) (γ : ℝ) : Prop := ∃ C, MSBound Q γ C

def MSUnbounded (Q : MSPoint) (γ : ℝ) : Prop :=
  ∀ target : ℝ, ∃ φ ξ, MSDomain φ ξ ∧ massNorm (msWave Q φ ξ) = 1 ∧
    msForm Q γ φ ξ < target

lemma ms_B_pos (Q : MSPoint) : 0 < msB Q := by
  have := Q.mass
  unfold msB
  positivity

def msLab (Q : MSPoint) : LabPoint :=
  ⟨1/(1+Q.m),msB Q*Q.μ,by have := Q.mass; positivity,
    by have := Q.mass; exact (div_lt_one (by positivity)).mpr (by linarith),
    mul_pos (ms_B_pos Q) Q.shift⟩

def msCoupling (Q : MSPoint) (γ : ℝ) := γ/(2*π^2*msB Q)

lemma ms_lab_b (Q : MSPoint) : 1-(msLab Q).a = msB Q := by
  have := Q.mass
  simp only [msLab,msB,add_comm Q.m 1]
  field_simp
  ring

lemma ms_lab_ratio (Q : MSPoint) : (msLab Q).a/(1-(msLab Q).a) = 1/Q.m := by
  rw [ms_lab_b]
  have := Q.mass
  simp only [msLab,msB,add_comm Q.m 1]
  field_simp

lemma ms_lab_energy (Q : MSPoint) (x : Lab) :
    labEnergy (msLab Q) x = msB Q * (msH Q x+Q.μ) := by
  have := Q.mass
  rw [labEnergy,ms_lab_b]
  simp only [msLab,msH,msB,add_comm Q.m 1]
  field_simp

lemma ms_lab_diag (Q : MSPoint) (q : Site) : labD (msLab Q) q = √(msB Q) * msD Q q := by
  have := Q.mass
  rw [labD,ms_lab_b,msD,← Real.sqrt_mul (ms_B_pos Q).le]
  congr 1
  simp only [msLab,msB,add_comm Q.m 1]
  field_simp

lemma ms_g_singular (Q : MSPoint) (ξ : LabCharge) :
    singularWave (msLab Q) (amplitude (msB Q) ξ) = msG Q ξ := by
  funext x
  rw [amplitude_singular,singularWave,ms_lab_energy,smul_smul]
  have hb := ms_B_pos Q
  rw [show msB Q*(1/(msB Q*(msH Q x+Q.μ))) = 1/(msH Q x+Q.μ) by
    rw [one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul,one_div]]
  rfl

lemma ms_regular_part (Q : MSPoint) (φ : Wave) (ξ : LabCharge) :
    regularPart (msLab Q) (msWave Q φ ξ) (amplitude (msB Q) ξ) = φ := by
  rw [regularPart,msWave,ms_g_singular,add_sub_cancel_right]

lemma ms_fermionic (Q : MSPoint) {φ : Wave} {ξ : LabCharge} (h : MSDomain φ ξ) :
    AEFermionic (msWave Q φ ξ) := by
  rw [msWave,← ms_g_singular]
  exact fermionic_add_ae h.fermionic (fermionic_ae (singular_fermionic _ _))

end
end Stability
