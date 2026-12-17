import Stability.TrioChargeClosed
import Stability.SingularCompletion

/-! The trimer domain on measurable representatives, including descent
to almost-everywhere equivalence classes. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 660000

abbrev TrioData := TrioWave × Vector3

def trioFormEnergy (P : LabPoint) (ν : ℝ) (x : TrioData) :=
  trioForm P ν x.1 x.2 + controlShift ν * massNorm x.1

theorem trio_singular_map (P : LabPoint) :
    SingularMap (trioSingular P) (trioEnergy P.a P.μ) (4*π^2/√P.μ) :=
  ⟨trio_singular_measurable P,trio_singular_sub P,trio_singular_bound P,trio_singular_unique⟩

lemma trio_singular_zero (P : LabPoint) : trioSingular P 0 = 0 := by
  funext p
  simp [trioSingular,trioJump]

lemma trio_singular_add (P : LabPoint) (u v : Vector3) :
    trioSingular P (u+v) = trioSingular P u+trioSingular P v := by
  funext p
  rw [Pi.add_apply,trioSingular,trioSingular,trioSingular,← smul_add]
  congr 1
  simp only [trioJump,Pi.add_apply]
  abel

lemma trio_regular_sub (P : LabPoint) (φ ψ : TrioWave) (u v : Vector3) :
    trioRegular P (φ-ψ) (u-v) = trioRegular P φ u - trioRegular P ψ v := by
  simp only [trioRegular,trio_singular_sub]
  abel

lemma trio_regular_add (P : LabPoint) (φ ψ : TrioWave) (u v : Vector3) :
    trioRegular P (φ+ψ) (u+v) = trioRegular P φ u + trioRegular P ψ v := by
  simp only [trioRegular,trio_singular_add]
  abel

lemma trio_regular_smul (P : LabPoint) (z : ℂ) (φ : TrioWave) (u : Vector3) :
    trioRegular P (z • φ) (z • u) = z • trioRegular P φ u := by
  rw [trioRegular,trioRegular,trio_singular_cmul,smul_sub]

variable {P : LabPoint} {φ ψ : TrioWave} {u v : Vector3}

lemma trio_regular_measurable_of_data (h : TrioAdmissible P φ u) :
    Measurable (trioRegular P φ u) := trio_regular_measurable _ h.measurable h.charge.1

lemma trio_admissible_sub (h : TrioAdmissible P φ u) (k : TrioAdmissible P ψ v) :
    TrioAdmissible P (φ-ψ) (u-v) := by
  refine ⟨trio_initial_sub h.charge k.charge,h.measurable.sub k.measurable,
    L2_sub h.measurable k.measurable h.finite k.finite,?_⟩
  unfold trioDensity
  rw [trio_regular_sub]
  exact weighted_sub (trio_energy_measurable P.a P.μ) (fun x => (trio_energy_pos P x).le)
    (trio_regular_measurable_of_data h) (trio_regular_measurable_of_data k) h.regular k.regular

lemma trio_admissible_add (h : TrioAdmissible P φ u) (k : TrioAdmissible P ψ v) :
    TrioAdmissible P (φ+ψ) (u+v) := by
  refine ⟨trio_initial_add h.charge k.charge,h.measurable.add k.measurable,
    L2_add h.measurable k.measurable h.finite k.finite,?_⟩
  unfold trioDensity
  rw [trio_regular_add]
  exact weighted_add (trio_energy_measurable P.a P.μ) (fun x => (trio_energy_pos P x).le)
    (trio_regular_measurable_of_data h) (trio_regular_measurable_of_data k) h.regular k.regular

lemma trio_density_scale (P : LabPoint) (φ : TrioWave) (u : Vector3) (z : ℂ) :
    trioDensity P (z • φ) (z • u) = ‖z‖^2 • trioDensity P φ u := by
  funext p
  rw [trioDensity,trio_regular_smul,Pi.smul_apply,norm_smul,mul_pow,Pi.smul_apply,
    smul_eq_mul,trioDensity]
  ring

lemma trio_admissible_smul (z : ℂ) (h : TrioAdmissible P φ u) :
    TrioAdmissible P (z • φ) (z • u) := by
  refine ⟨trio_initial_cmul z h.charge,(measurable_const (a:=z)).smul h.measurable,?_,?_⟩
  · simp only [Pi.smul_apply,norm_smul,mul_pow]
    exact h.finite.const_mul _
  rw [trio_density_scale]
  exact h.regular.smul _

lemma trio_admissible_zero (P : LabPoint) : TrioAdmissible P 0 0 := by
  simpa only [trio_singular_zero] using trio_singular_admissible P trio_initial_zero

lemma trio_singular_congr (P : LabPoint) (h : u =ᵐ[volume] v) :
    trioSingular P u =ᵐ[volume] trioSingular P v := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hx hy
  rw [trioSingular,trioSingular,trioJump,trioJump,hx,hy]

lemma trio_density_congr (P : LabPoint) (he : φ =ᵐ[volume] ψ) (h : u =ᵐ[volume] v) :
    trioDensity P φ u =ᵐ[volume] trioDensity P ψ v := by
  filter_upwards [he,trio_singular_congr P h] with p hx hy
  simp only [trioDensity,trioRegular,Pi.sub_apply,hx,hy]

theorem trio_admissible_congr (he : φ =ᵐ[volume] ψ) (hm : Measurable ψ)
    (h : TrioAdmissible P φ u) : TrioAdmissible P ψ u :=
  ⟨h.charge,hm,h.finite.congr (he.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx),
    h.regular.congr (trio_density_congr P he EventuallyEq.rfl)⟩

theorem trio_full_unique (ν : ℝ) (h : TrioAdmissible P φ u) (k : TrioAdmissible P ψ v)
    (he : φ =ᵐ[volume] ψ) : trioForm P ν φ u = trioForm P ν ψ v := by
  have hu := trio_unique (trio_admissible_congr he k.measurable h) k
  rw [trioForm,trioForm,integral_congr_ae (trio_density_congr P he hu),trio_T_congr P hu,
    norm_congr_ae he,norm_congr_ae hu]

theorem cdf_unique (Q : MSPoint) (γ : ℝ) (h : CDFDomain Q φ u) (k : CDFDomain Q ψ v)
    (he : φ =ᵐ[volume] ψ) : cdfForm Q γ φ u = cdfForm Q γ ψ v := by
  rw [cdf_form_equality Q γ h,cdf_form_equality Q γ k]
  exact trio_full_unique _ ((cdf_domain _ _ _).mp h).2 ((cdf_domain _ _ _).mp k).2 he

end
end Stability

