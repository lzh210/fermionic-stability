import Stability.ChannelGaps

/-! From homogeneous channel gaps to the positive-shift coercivity.
All shifts are allowed. The two parts of the decomposition need only
belong to the homogeneous weighted space. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

lemma critical_tangent {r : ℝ} (hr : 0 < r) (he : row r = 1) :
    tangent (1-lightMass r) = r := by
  have hb := critical_light hr he
  have ha := sub_pos.mpr (light_parameters hb).1
  have hc := sub_lt_self 1 hb.1
  have ht : 0 < tangent (1-lightMass r) := by
    have : 0 < 1-(1-lightMass r)^2 := by nlinarith
    unfold tangent; positivity
  apply ratio_strict.injOn ht hr
  rw [ratio_tangent ha hc,sub_sub_cancel]
  have : 0 < 1+ratio r := by linarith [(root_bound hr he).1]
  unfold lightMass
  field_simp
  ring

lemma critical_angular {r : ℝ} (hr : 0 < r) (he : row r = 1) :
    angularNorm (1-lightMass r) = 1 := by
  have hb := critical_light hr he
  rw [norm_eq_row (sub_pos.mpr (light_parameters hb).1) (sub_lt_self _ hb.1),
    critical_tangent hr he, he]

lemma shift_factorization {D σ : ℝ} (hD : 0 < D) (hs : 0 < σ) :
    D*√(1+(10*√σ/D/10)^2) = √(D^2+σ) := by
  conv_lhs => lhs; rw [← Real.sqrt_sq hD.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  rw [Real.sq_sqrt hs.le]

variable {b σ : ℝ} {f g h : Pair3 → ℂ}

theorem shift_density (hb : b ∈ Ioc (0:ℝ) (137/2000)) (hs : 0 < σ)
    {p : Pair3} (hp : 0 < homD b p) (hf : g p + h p = f p) :
    √σ/50*‖f p‖^2 ≤
    (internalDiagonal b σ f p-diagonalDensity b f p) +
    8/225*((diagonalDensity b g p-heavySigned b (10*√σ) p * ‖g p‖^2)+
      (diagonalDensity b h p-relativeSigned b (10*√σ) p * ‖h p‖^2)) := by
  have ha := (light_parameters hb).1
  have hX := (div_le_one hp).mpr (heavy_energy_le hb.1 ha p)
  have hv := (div_le_one hp).mpr (relative_energy_le hb.1 ha p)
  have hj := pointwise_shift (x:=10*√σ/homD b p) (by positivity)
    hX hv (internal_separation hb hp) (g p) (h p)
  simp only [hf,real_inner_self_eq_norm_sq] at hj
  have he : internalD b σ p = _ := (shift_factorization hp hs).symm
  have hl : homD b p * (10*√σ/homD b p/10/50) = √σ/50 := by field_simp
  simp only [internalDiagonal,he,diagonalDensity,show momentumDiagonal b p.1 p.2 = homD b p from rfl,heavySigned,relativeSigned,signedPrice]
  rw [← hl]
  linarith only [mul_le_mul_of_nonneg_left hj hp.le]


lemma shift_integral (hb : b ∈ Ioc (0:ℝ) (137/2000)) (hc : angularNorm (1-b) = 1)
    (hs : 0 < σ) (hf : BaseCharge b f) (hi : Integrable (internalDiagonal b σ f))
    (hg : BaseCharge b g) (hh : BaseCharge b h) (hv : ∀ᵐ p, g p+h p=f p) :
    √σ/50 * massNorm f ≤ (∫ p, internalDiagonal b σ f p) - cost6 (homD b) f +
    8/225*((cost6 (homD b) g - oddInternal (1-b) (g ∘ Prod.swap)) + pairDefect b h) := by
  have ha := (light_parameters hb).1
  have ht : 0 < 10*√σ := by positivity
  have hF := internal_L2 hs hf.meas hi
  obtain ⟨hG,hG'⟩ := heavy_signed_internal hb.1 ha hc ht hg
  obtain ⟨hH,hH'⟩ := pair_signed_internal hb.1 ha ht hh
  apply le_trans (b:=(∫ p, internalDiagonal b σ f p) - cost6 (homD b) f +
    8/225*((cost6 (homD b) g-cost6 (heavySigned b (10*√σ)) g)+
      (cost6 (homD b) h-cost6 (relativeSigned b (10*√σ)) h)))
  · have hv₁ := hi.sub hf.finite
    have hv₂ := hg.finite.sub hG
    have hv₃ := hh.finite.sub hH
    have w := integral_mono_ae (hF.const_mul (√σ/50)) (hv₁.add ((hv₂.add hv₃).const_mul (8/225))) (by
      filter_upwards [homD_ae_positive hb.1 ha,hv] with p hp hvp
      exact shift_density hb hs hp hvp)
    rw [integral_const_mul,integral_add' hv₁ ((hv₂.add hv₃).const_mul _), integral_const_mul,
      integral_add' hv₂ hv₃,integral_sub' hi hf.finite,integral_sub' hg.finite hG,
      integral_sub' hh.finite hH] at w
    exact w
  unfold pairDefect
  linarith only [hG',hH']

theorem shift_from_gaps {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hs : 0 < σ) (hf : BaseCharge (lightMass r) f)
    (hi : Integrable (internalDiagonal (lightMass r) σ f))
    (hg : BaseCharge (lightMass r) g) (hh : BaseCharge (lightMass r) h)
    (hv : ∀ᵐ p, g p+h p=f p) :
    √σ/50 * massNorm f ≤ (∫ p, internalDiagonal (lightMass r) σ f p) -
      cost6 (homD (lightMass r)) f +
      1/25*(singleDefect (lightMass r) g+pairDefect (lightMass r) h) := by
  have hb := critical_light hr he
  have hc := critical_angular hr he
  linarith only [shift_integral hb hc hs hf hi hg hh hv,light_absorption hr he hc hg,
    pair_defect_nonneg hb.1 (light_parameters hb).1 hh]

end
end Stability
