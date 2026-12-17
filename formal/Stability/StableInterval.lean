import Stability.Decomposition
import Stability.Critical
import Stability.Shift

/-! Closed-interval interpolation for the actual charge and particle
forms. The endpoint estimate is an explicit hypothesis. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 850000

lemma species_norm (u : LabCharge) : massNorm (u ∘ siteSpecies) = massNorm u := by
  exact preserving_site_species.integral_comp
    (involution_embedding preserving_site_species.measurable (fun _ => rfl))
    (fun q => ‖u q‖^2)

lemma species_diagonal (P : LabPoint) (u : LabCharge) (q : Site) :
    labDiag (reciprocal P) (u ∘ siteSpecies) (siteSpecies q) = labDiag P u q := by
  dsimp only [labDiag,labD,reciprocal,siteSpecies,Function.comp_apply,Prod.swap]
  congr 2
  ring

lemma species_cross (P : LabPoint) (u : LabCharge) (x : Lab) :
    labCross (reciprocal P) (u ∘ siteSpecies) (exchangeSpecies x) = labCross P u x := by
  simp only [labCross,reciprocal_lab_energy,Function.comp_apply,
    show heavySwap (exchangeSpecies x) = exchangeSpecies (lightSwap x) from rfl,
    show lightSwap (exchangeSpecies x) = exchangeSpecies (heavySwap x) from rfl,
    show bothSwap (exchangeSpecies x) = exchangeSpecies (bothSwap x) from rfl,
    reciprocal_lab_site,add_comm (u (site (lightSwap x))) (u (site (heavySwap x)))]

theorem species_T (P : LabPoint) (u : LabCharge) :
    labT (reciprocal P) (u ∘ siteSpecies) = labT P u := by
  unfold labT
  rw [← preserving_site_species.integral_comp
    (involution_embedding preserving_site_species.measurable (fun _ => rfl))
    (labDiag (reciprocal P) (u ∘ siteSpecies)),
    ← preserving_species.integral_comp
    (involution_embedding preserving_species.measurable (fun _ => rfl))
    (labCross (reciprocal P) (u ∘ siteSpecies))]
  simp_rw [species_diagonal,species_cross]

def ChargeLower (P : LabPoint) : Prop :=
  ∀ u : Site → ℂ, Initial u → √P.μ/50*massNorm u ≤ labT P u

def CriticalEstimate (r : ℝ) : Prop :=
  ∀ P : LabPoint, P.a/(1-P.a) = ratio r → ChargeLower P

lemma species_lower (P : LabPoint) (h : ChargeLower P) : ChargeLower (reciprocal P) := by
  intro u hu
  have hh := h (u ∘ siteSpecies) (initial_species hu)
  rw [species_norm] at hh
  have he := species_T P (u ∘ siteSpecies)
  exact hh.trans_eq he.symm

lemma endpoint_interpolation {P R : LabPoint} (ha : 1/2 < P.a)
    (hμ : P.μ = R.μ) (h₀ : 1-P.a ≤ R.a) (h₁ : R.a ≤ P.a)
    (h : ChargeLower P) : ChargeLower R := by
  let θ := (R.a-(1-P.a))/(2*P.a-1)
  have hd : 0 < 2*P.a-1 := by linarith
  have hk : θ*(2*P.a-1) = R.a-(1-P.a) := div_mul_cancel₀ _ hd.ne'
  have hw : θ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₀) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have hn : LabMix θ P (reciprocal P) R := by
    refine ⟨hw,?_,?_⟩
    · dsimp [reciprocal]
      linarith only [hk]
    · dsimp [reciprocal]
      rw [hμ]; linarith
  intro u hu
  have hf := h u hu
  have hg := species_lower P h u hu
  change √P.μ/50*massNorm u ≤ _ at hg
  rw [hμ] at hf hg
  apply le_trans _ (lab_concavity hn hu)
  linarith only [mul_le_mul_of_nonneg_left hf hw.1,
    mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hw.2)]

theorem critical_interval {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hc : CriticalEstimate r) (P : LabPoint)
    (h₀ : 1/(ratio r) ≤ P.a/(1-P.a)) (h₁ : P.a/(1-P.a) ≤ ratio r) :
    ChargeLower P := by
  have hα : 1 < ratio r := by linarith [(root_bound hr he).1]
  have hp : 0 < ratio r := by linarith
  have hq : 0 < 1+ratio r := by positivity
  have hd := sub_pos.mpr P.small
  let R : LabPoint := ⟨ratio r/(1+ratio r),P.μ,by positivity,
    (div_lt_one hq).mpr (by linarith),P.shift⟩
  have hR : R.a/(1-R.a) = ratio r := by
    dsimp only [R]
    rw [div_eq_iff (show 1-ratio r/(1+ratio r) ≠ 0 from (sub_pos.mpr R.small).ne')]
    field_simp
    ring
  apply endpoint_interpolation (P:=R) (R:=P) _ rfl _ _ (hc R hR)
  · dsimp only [R]
    rw [lt_div_iff₀ hq]
    linarith
  · dsimp only [R]
    rw [sub_le_comm,le_div_iff₀ hq]
    linarith [(div_le_div_iff₀ hp hd).mp h₀]
  · dsimp only [R]
    rw [le_div_iff₀ hq]
    linarith [(div_le_iff₀ hd).mp h₁]

def withShift (P : LabPoint) (μ : ℝ) (hp : 0 < μ) : LabPoint :=
  ⟨P.a,μ,P.pos,P.small,hp⟩

lemma full_lower_shifted {P : LabPoint} {ψ : Lab → ℂ} {u : Site → ℂ}
    (h : Admissible P ψ u) (c : ChargeLower P) {ν : ℝ} (hν : 0 ≤ √P.μ/50+ν) :
    -P.μ*massNorm ψ ≤ fullForm P ν ψ u := by
  have hr : 0 ≤ ∫ x, fullDensity P ψ u x :=
    integral_nonneg (fun x => mul_nonneg (lab_energy_positive P x).le (sq_nonneg _))
  have hn : 0 ≤ massNorm u := integral_nonneg (fun _ => sq_nonneg _)
  have ht := c u h.charge
  have hh := lower_bound (σ:=√P.μ) (n:=massNorm ψ) (T:=labT P u)
    (F:=fullForm P ν ψ u) hn hν (by linarith) (by
      rw [Real.sq_sqrt P.shift.le,fullForm]
      linarith)
  rwa [Real.sq_sqrt P.shift.le] at hh

theorem critical_full_bound {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hc : CriticalEstimate r) {P : LabPoint} {ψ : Lab → ℂ} {u : Site → ℂ}
    (h₀ : 1/(ratio r) ≤ P.a/(1-P.a)) (h₁ : P.a/(1-P.a) ≤ ratio r)
    (h : Admissible P ψ u) (ν : ℝ) :
    -2500*(max 0 (-ν))^2*massNorm ψ ≤ fullForm P ν ψ u := by
  have hb (μ : ℝ) (hm : 0 < μ) (hν : 0 ≤ √μ/50+ν) :
      -μ*massNorm ψ ≤ fullForm P ν ψ u := by
    let R := withShift P μ hm
    obtain ⟨ha,hf⟩ := full_shift (P:=P) (R:=R) rfl h ν
    rw [← hf]
    exact full_lower_shifted ha (critical_interval hr he hc R h₀ h₁) hν
  rcases lt_or_ge ν 0 with hn|hn
  · rw [max_eq_right (by linarith : 0 ≤ -ν),show -2500*(-ν)^2 = -(50*(-ν))^2 by ring]
    have hz : 0 < -ν := neg_pos.mpr hn
    apply hb _ (by positivity)
    rw [Real.sqrt_sq (by positivity)]
    linarith
  rw [max_eq_left (by linarith : -ν ≤ 0)]
  norm_num
  by_contra! hf
  have hp : 0 ≤ massNorm ψ := integral_nonneg (fun _ => sq_nonneg _)
  let μ := -fullForm P ν ψ u / (massNorm ψ+1)
  have hm : 0 < μ := div_pos (neg_pos.mpr hf) (by positivity)
  have hk : μ*(massNorm ψ+1) = -fullForm P ν ψ u := div_mul_cancel₀ _ (by positivity)
  linarith [hb μ hm (by positivity)]

end
end Stability
