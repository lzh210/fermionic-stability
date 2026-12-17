import Stability.SpatialIntegral

/-! One full spatial integration of the center cost, with integrability.
The other spectator and the pair center remain free. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def spatialFactor (c ρ s w : ℝ) := s*(s^2+ρ^2*w^2)/(64*π^4*ρ*jacK c^5*w^3)

variable {c d e R ρ s w S T : ℝ} {k h z : Momentum}

lemma affine_integral_upper {f g : Momentum → ℝ} {v : ℝ}
    (hR : 0 < R) (a : Momentum) (hm : Measurable f) (hn : ∀ᵐ x, 0 ≤ f x)
    (hb : ∀ x, f (R • x-a) ≤ g x) (hg : HasMoment g v) :
    Integrable f ∧ (∫ x, f x) ≤ R^3*v := by
  have hi := ((integrable_comp_smul_iff volume g (inv_pos.mpr hR).ne').mpr hg.1).comp_add_right a
  have he (x : Momentum) : f x ≤ g (R⁻¹ • (x+a)) := by
    simpa only [smul_inv_smul₀ hR.ne',add_sub_cancel_right] using hb (R⁻¹ • (x+a))
  have hf : Integrable f := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [hn] with x hx
    exact (Real.norm_of_nonneg hx).le.trans (he x)
  refine ⟨hf,(integral_mono hf hi he).trans_eq ?_⟩
  rw [integral_add_right_eq_self (fun x => g (R⁻¹ • x)),Measure.integral_comp_smul_of_nonneg
    _ g _ (hR:=(inv_pos.mpr hR).le),finrank_euclideanSpace,Fintype.card_fin,
    inv_pow,inv_inv,smul_eq_mul,hg.2]

lemma spatial_prefactor (K X Y : ℝ) (hK : 0 < K) (hr : 0 < ρ) (hR : 0 < R)
    (hw : 0 < w) (hs : 0 < s) :
    2*π^2*R^3*s^2*(s^2+ρ^2*w^2)/(ρ*w) * (X/(K*R*w^2)) *
      (Y/(128*π^6*K^4*R^8*s)) =
    (s*(s^2+ρ^2*w^2)/(64*π^4*ρ*K^5*w^3)/R^6) * (X*Y) := by
  field_simp
  ring

theorem spatial_cost_upper (hS : SliceScale c R w k h)
    (hw : jacRatio c*‖k‖ = R*w) (hs : 0 < s) (hz : ‖z‖ = s)
    (hd : 0 < d) (he : 0 ≤ e) (hr : 0 < ρ) (h₁ : 0 < S) (h₂ : 0 < T) (x : Momentum) :
    centerCost c d e (ρ*jacRatio c) (R • z) (k,spatialP c R k x) ≤
      (spatialFactor c ρ s w/R^6) *
      (priceAt (tangentPrice c d e w S T) h x * spatialQuad c w s h z x) := by
  have hj := jac_k_pos hS.pos hS.small
  have hR := hS.radius
  have hW := hS.width
  have hQ := spatial_quad_nonneg hS hs hz x
  simp only [centerCost,spatial_intensity hS hs hz,spatial_multiplier ρ hR hw hz]
  rw [spatialFactor,← spatial_prefactor _ _ _ hj hr hR hW hs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (spatial_price_upper hS hd he h₁ h₂ x) (by positivity)) (by positivity)

theorem spatial_slice_upper (hS : SliceScale c R w k h)
    (hw : jacRatio c*‖k‖ = R*w) (hs : 0 < s) (hz : ‖z‖ = s)
    (hd : 0 < d) (he : 0 ≤ e) (hr : 0 < ρ) (h₁ : 0 < S) (h₂ : 0 < T)
    (hn : ∀ᵐ P, 0 ≤ actionPrice c d e (k,P)) :
    Integrable (fun P => centerCost c d e (ρ*jacRatio c) (R • z) (k,P)) ∧
    (∫ P, centerCost c d e (ρ*jacRatio c) (R • z) (k,P)) ≤ spatialFactor c ρ s w/R^3 *
      spatialSum (tangentPrice c d e w S T) c w s h z := by
  have hR := hS.radius
  have hl := jac_ratio_pos hS.pos hS.small
  have hm := (center_cost_meas c d e (ρ*jacRatio c)).of_uncurry_left (x:=R • z)
  have hZ : R • z ≠ 0 := smul_ne_zero hR.ne' (norm_pos_iff.mp (hz.symm ▸ hs))
  obtain ⟨hi,hv⟩ := affine_integral_upper hR (lightShift c k)
    (hm.comp (show Measurable (fun P : Momentum => (k,P)) by fun_prop))
    (hn.mono fun P hu =>
    center_cost_nonneg hS.pos hS.small (mul_pos hr hl) hu hZ)
    (spatial_cost_upper hS hw hs hz hd he hr h₁ h₂)
    (moment_scale _ (spatial_moment _ hS.pos hS.small hS.width s h z))
  refine ⟨hi,hv.trans_eq ?_⟩
  field_simp

end
end Stability
