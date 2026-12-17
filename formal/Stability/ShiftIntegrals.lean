import Stability.Resolvent

/-! Three scalar improper integrals for the reciprocal-radius method. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 550000

def qRad (s : ℝ) := ((s-1)/(s+1))^2

lemma q_rad_range {s : ℝ} (hs : 0 ≤ s) : qRad s ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  unfold qRad
  field_simp
  linarith

lemma q_rad_main :
    (∫ s in Ioi (0:ℝ), s*qRad s/(1+s^2)^2) = (π-3)/2 := by
  let g := fun s : ℝ => arctan s + (1/2)/(1+s^2) + 1/(s+1)
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivAt g (s*qRad s/(1+s^2)^2) s := by
    have hn : 0 ≤ s := hs
    have hv := hasDerivAt_id' s
    have ha := (hasDerivAt_const s (1/2:ℝ)).div ((hv.pow 2).const_add 1) (by norm_num; positivity)
    have hb := (hasDerivAt_const s (1:ℝ)).div (hv.add_const 1) (by positivity)
    unfold g qRad
    convert ((hasDerivAt_arctan s).add ha).add hb using 1
    norm_num
    field_simp
    ring
  have h₁ : Tendsto (fun s : ℝ => (1/2)/(1+s^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))
  have h₂ : Tendsto (fun s : ℝ => 1/(s+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id)
  have hl : Tendsto g atTop (𝓝 (π/2+0+0)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).add h₁).add h₂
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun _ hs => by have h : (0:ℝ)<_ := hs; unfold qRad; positivity) hl
  rw [hv]
  simp [g]
  ring

lemma q_rad_upper :
    (∫ s in Ioi (0:ℝ), s/(1+s)^4) = 1/6 := by
  let g := fun s : ℝ => (1/3)/(1+s)^3 - (1/2)/(1+s)^2
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivAt g (s/(1+s)^4) s := by
    have hn : 0 ≤ s := hs
    have hv := (hasDerivAt_id' s).const_add 1
    have da := (hasDerivAt_const s (1/3:ℝ)).div (hv.pow 3) (by norm_num; positivity)
    have db := (hasDerivAt_const s (1/2:ℝ)).div (hv.pow 2) (by norm_num; positivity)
    unfold g
    convert da.sub db using 1
    norm_num
    field_simp
    ring
  have hv : Tendsto (fun s : ℝ => 1+s) atTop atTop := tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have h₁ : Tendsto (fun s : ℝ => (1/3)/(1+s)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hv)
  have h₂ : Tendsto (fun s : ℝ => (1/2)/(1+s)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hv)
  have hl : Tendsto g atTop (𝓝 (0-0:ℝ)) := h₁.sub h₂
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ hs =>
    by have h : (0:ℝ)<_ := hs; positivity) hl]
  norm_num [g]

lemma q_rad_double :
    (∫ s in Ioi (0:ℝ), qRad s/(1+s^2)) = 2-π/2 := by
  let g := fun s : ℝ => -arctan s - 2/(s+1)
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivAt g (qRad s/(1+s^2)) s := by
    have hn : 0 ≤ s := hs
    have hv := (((hasDerivAt_id' s).add_const 1).inv (by positivity)).const_mul 2
    unfold g qRad
    simp only [div_eq_mul_inv]
    convert (hasDerivAt_arctan s).neg.sub hv using 1
    norm_num
    field_simp
    ring
  have h : Tendsto (fun s : ℝ => 2/(s+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id)
  have hl : Tendsto g atTop (𝓝 (-(π/2)-0)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).neg.sub h
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ => by unfold qRad; positivity) hl]
  simp [g]
  ring

end
end Stability
