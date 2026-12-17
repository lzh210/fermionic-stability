import Stability.LightSchur

/-! Assembly of the six-dimensional light estimate from the actual
quadratic form and the critical equation. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section

theorem fiber_estimate {X Y Z E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)] {f : X × Y → E} {g : X × Z → ℝ}
    (hf : Measurable f) (hg : Integrable g)
    (h : ∀ᵐ x, Integrable (fun y => f (x,y)) ∧
      (∫ y, ‖f (x,y)‖) ≤ ∫ z, g (x,z)) :
    Integrable f ∧ (∫ p, ‖f p‖) ≤ ∫ q, g q := by
  rw [Measure.volume_eq_prod X Z] at hg
  have hh : Integrable (fun x => ∫ y, ‖f (x,y)‖) := by
    apply hg.integral_prod_left.mono'
    · exact (hf.norm.aestronglyMeasurable (μ:=volume.prod volume)).integral_prod_right'
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hx.2
  have hi : Integrable f (volume.prod volume) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨h.mono fun _ hx => hx.1,hh⟩
  rw [Measure.volume_eq_prod X Y,Measure.volume_eq_prod X Z]
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi.norm,integral_prod _ hg]
  exact integral_mono_ae hh hg.integral_prod_left (h.mono fun _ hx => hx.2)

abbrev Charge := Momentum × Momentum → ℂ
abbrev ExchangeDomain := Momentum × (Momentum × Momentum)
def diagonalDensity (b : ℝ) (u : Charge) (q : Momentum × Momentum) :=
  momentumDiagonal b q.1 q.2*‖u q‖^2

def lightDensity (b : ℝ) (u : Charge) (p : ExchangeDomain) :=
  kernelForm (oddExchange b p.1) (fun k => u (p.1,k)) p.2

def lightCostDensity (b : ℝ) (u : Charge) (q : Momentum × Momentum) :=
  lightPrice b q.1 q.2 * ‖u q‖^2

lemma light_cost_integrable {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000))
    {u : Momentum × Momentum → ℂ} (hu : Measurable u) (hi : Integrable (diagonalDensity b u)) :
    Integrable (lightCostDensity b u) := by
  apply (hi.const_mul (23/1000:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold lightCostDensity lightPrice momentumDiagonal
    fun_prop
  filter_upwards with q
  obtain ⟨hn,hp⟩ := light_price_bound hb q.1 q.2
  unfold lightCostDensity diagonalDensity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ lightPrice b q.1 q.2*‖u q‖^2),
      ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

theorem light_full_schur {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000))
    {u : Momentum × Momentum → ℂ} (hu : Measurable u) (hi : Integrable (diagonalDensity b u)) :
    Integrable (lightDensity b u) ∧
    (∫ p, ‖lightDensity b u p‖) ≤ ∫ q, lightCostDensity b u q := by
  have h₁ := light_cost_integrable hb hu hi
  apply fiber_estimate _ h₁
  · rw [Measure.volume_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with p hp
    exact light_exchange_schur hb p (u := fun k => u (p,k))
      (by fun_prop) hp
  unfold lightDensity kernelForm oddExchange exchangeKernel kinetic reflected lightShift
  fun_prop

def spectatorDensity (b : ℝ) (u : Charge) (q : Momentum × Momentum) :=
  heavyD b*‖q.2‖^2/momentumDiagonal b q.1 q.2*‖u q‖^2

theorem critical_light_form {r : ℝ} (hr : 0 < r) (he : row r = 1)
    {u : Momentum × Momentum → ℂ} (hu : Measurable u) (hi : Integrable (diagonalDensity (lightMass r) u)) :
    Integrable (lightDensity (lightMass r) u) ∧
    ‖∫ p, lightDensity (lightMass r) u p‖ ≤
      23/1000 * ∫ q, spectatorDensity (lightMass r) u q := by
  have hv := light_full_schur (critical_light hr he) hu hi
  refine ⟨hv.1,(norm_integral_le_integral_norm _).trans (hv.2.trans ?_)⟩
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with q
  unfold lightCostDensity lightPrice lightLimit spectatorDensity
  ring

end
end Stability

