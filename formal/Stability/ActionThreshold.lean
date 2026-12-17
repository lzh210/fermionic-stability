import Stability.OverlapIntegral

/-! An explicit sufficient condition involving only the weighted
norms of the two compositions of the integral kernels. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 680000

variable {r b d C : ℝ} {v f : Pair3 → ℂ}

theorem heavy_action_upper (hr : 0 < r) (he : row r = 1) (hm : b = lightMass r)
    (hf : BaseCharge b f) (hv : BaseCharge b v)
    (hd : 0 < d) (est : ActionEstimate (1-b) d 1 C) :
    oddInternal (1-b) ((response b f+v) ∘ Prod.swap) ≤
    (d+C)*variance6 b f + cost6 (homD b) v - 3/40 * (∫ p, spectatorDensity b v p) := by
  have hb := critical_light hr he
  rw [← hm] at hb
  have ha := (light_parameters hb).1
  obtain ⟨hi,hi'⟩ := penalty_estimate hb.1 ha hf
  obtain ⟨hj,hj'⟩ := est _ (base_flip hf)
  rw [variance_flip] at hj'
  obtain ⟨hk,hk'⟩ := density_flip hj
  obtain ⟨hl,hl'⟩ := gap_integral hb.1 ha hv
  have h := swapped_increment hb.1 ha (response_base hb.1 ha hf) hv
    (((hi.const_mul d).add hk).add hl) (heavy_action_point hr he hd f v hm)
  rw [integral_add' ((hi.const_mul d).add hk) hl,integral_add' (hi.const_mul d) hk,
    integral_const_mul,hk',hl'] at h
  linarith only [h,(heavy_price_estimate hb.1 ha hv).2,hj',mul_le_mul_of_nonneg_left hi' hd.le]

theorem overlap_of_actions (hr : 0 < r) (he : row r = 1) (hm : b = lightMass r)
    {D E H L : ℝ} (hD : 0 < D) (hE : 0 < E)
    (hH : ActionEstimate (1-b) D 1 H) (hL : ActionEstimate b E 0 L)
    (cost : (D+H)+75/52*(E+L) ≤ (24/25:ℝ)^2) :
    InternalOverlap b := by
  intro f v hf hv
  have hb := critical_light hr he
  rw [← hm] at hb
  have ha := (light_parameters hb).1
  have h₁ := heavy_action_upper hr he hm hf hv hD hH
  have h₂ := light_action_upper hb.1 ha hf hE hL
  have h₃ := light_quadratic_bound hb.1 ha (response_base hb.1 ha hf) hv
  have h₄ : oddInternal b v ≤ 23/1000*(∫ p, spectatorDensity b v p) := by
    subst b
    exact light_internal_bound hr he hv
  unfold adverseSingle
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right cost (variance6_nonneg hb.1 ha hf)]

theorem action_threshold {α : ℝ} (h : CriticalRatio α)
    (hH : ActionEstimate (1-1/(1+α)) (47/200) 1 (594/1000))
    (hL : ActionEstimate (1/(1+α)) (31/1000) 0 (33/1000)) (P : LabPoint) (ν : ℝ) :
    (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
    (P.a/(1-P.a) ∈ Icc (1/α) α → BoundAt P ν (-2500*(max 0 (-ν))^2)) := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := root_exists_unique
  have hm := congrArg (fun t : ℝ => 1/(1+t)) ((critical_ratio_characterization hr he α).mp h)
  exact overlap_threshold h (overlap_of_actions hr he hm (by norm_num) (by norm_num) hH hL
    (by norm_num)) P ν

end
end Stability
