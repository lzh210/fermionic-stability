import Stability.StripGeometry

/-! A rectangular integral suffices for the full center cost.
Its integrability is a conclusion of this argument. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def StripEnvelope (c : ℝ) (P : StripPlan) (f : Plane → ℝ) : Prop :=
  ∀ {s u : ℝ} {h z : Momentum}, s ∈ Ioo (0:ℝ) 1 →
    StripData c s u h z → vectorDensity c P s h z ≤ f (s,u)

variable {c m C : ℝ} {k n : Momentum} {P : StripPlan} {f : Plane → ℝ}

lemma spectator_integral (hc : 0 < c) (hc' : c < 1) (hp : PlanPos P)
    (hf : StripEnvelope c P f) (hm : 0 < m) (hn : ‖n‖ = 1) (hk : k ≠ 0)
    (ha : ∀ᵐ x, 0 ≤ actionPrice c P.d P.e (k,x)) :
    (∫⁻ x, ENNReal.ofReal (centerCost c P.d P.e (P.ρ*jacRatio c) (m • n) (k,x))) ≤
    ENNReal.ofReal (densityPull m (jacRatio c) f (‖k‖,⟪n,k⟫/‖k‖)) := by
  have hl := jac_ratio_pos hc hc'
  have hr := norm_pos_iff.mpr hk
  let R := m+jacRatio c*‖k‖
  let s := compactCoord m (jacRatio c) ‖k‖
  have hR : 0 < R := by unfold R; positivity
  have hs : s ∈ Ioo (0:ℝ) 1 := compact_range hm hl hr
  obtain ⟨h₁,h₂⟩ := compact_pair (s:=s) (R:=R) hm hl hr rfl rfl
  have hS := slice_scale_of_radius hc hc' hR (sub_pos.mpr hs.2) h₂.symm
  have hg := compact_vectors hc hc' hR hs.1 h₂ hn hk
  have hx := tangent_size_pos hp.left P.S₁ hs.2
  have hy := tangent_size_pos hp.right P.T₁ hs.2
  obtain ⟨hi,hv⟩ := spatial_slice_upper hS h₂.symm hs.1 hg.norm_z hp.d hp.e hp.scale hx hy ha
  rw [smul_smul,h₁] at hi hv
  have hN : m • n ≠ 0 := smul_ne_zero hm.ne' (norm_pos_iff.mp (hn.symm ▸ zero_lt_one))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ha.mono fun x hu =>
    center_cost_nonneg hc hc' (mul_pos hp.scale hl) hu hN)]
  apply ENNReal.ofReal_le_ofReal
  refine hv.trans ?_
  rw [compact_factor hc hc' hm hr hp.scale (show s = _ from rfl) (show R = _ from rfl),mul_assoc]
  have hd : 0 ≤ densityJac m (jacRatio c) ‖k‖ := by unfold densityJac compactCoord; positivity
  exact mul_le_mul_of_nonneg_left (hf hs hg) hd

lemma spectator_pair (hc : 0 < c) (hc' : c < 1) (hp : PlanPos P)
    (hf : StripEnvelope c P f) (hF : Measurable f) (hm : 0 < m) (hn : ‖n‖ = 1) :
    (∫⁻ p, ENNReal.ofReal (centerCost c P.d P.e (P.ρ*jacRatio c) (m • n) p)) ≤
      stripIntegral f := by
  have ha := action_price_nonneg hc hc' hp.d hp.e
  rw [Measure.volume_eq_prod] at ha
  have hg := (center_cost_meas c P.d P.e (P.ρ*jacRatio c)).of_uncurry_left (x:=m • n)
  rw [Measure.volume_eq_prod,lintegral_prod _ hg.ennreal_ofReal.aemeasurable,
    ← compact_lintegral hn hm (jac_ratio_pos hc hc') hF]
  apply lintegral_mono_ae
  filter_upwards [momentum_ne_zero,Measure.ae_ae_of_ae_prod ha] with k hk hu
  exact spectator_integral hc hc' hp hf hm hn hk hu

theorem kernel_of_strip (hc : 0 < c) (hc' : c < 1) (hp : PlanPos P) (hC : 0 ≤ C)
    (hf : StripEnvelope c P f) (hF : Measurable f)
    (hb : stripIntegral f ≤ ENNReal.ofReal C) :
    KernelEstimate c P.d P.e (P.ρ*jacRatio c) C := by
  intro S hs
  have h := norm_pos_iff.mpr hs
  have hn : ‖‖S‖⁻¹ • S‖ = 1 := by simp [norm_smul,h.ne']
  have hu := (spectator_pair hc hc' hp hf hF h hn).trans hb
  rw [smul_inv_smul₀ h.ne'] at hu
  have hm := (center_cost_meas c P.d P.e (P.ρ*jacRatio c)).of_uncurry_left
    (x:=S) |>.aestronglyMeasurable (μ:=volume)
  have ha := action_price_nonneg hc hc' hp.d hp.e
  have hn' : 0 ≤ᶠ[ae volume] centerCost c P.d P.e (P.ρ*jacRatio c) S :=
    ha.mono fun p hv => center_cost_nonneg hc hc' (mul_pos hp.scale (jac_ratio_pos hc hc')) hv hs
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn').mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn' hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hC)

end
end Stability
