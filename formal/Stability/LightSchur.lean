import Stability.MomentumGeometry
import Stability.Schur

/-! The adverse odd light-exchange estimate on measurable complex charges
with finite diagonal norm, using the original kinetic denominator. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 1200000

def lightPrice (b : ℝ) (p k : Momentum) :=
  lightLimit b*‖k‖^2/momentumDiagonal b p k

def oddExchange (b : ℝ) (p : Momentum) (z : Momentum × Momentum) :=
  (exchangeKernel b p z.1 (reflected b p z.2)-exchangeKernel b p z.1 z.2)/2

lemma odd_kernel_measurable (b : ℝ) (p : Momentum) : Measurable (oddExchange b p) := by
  unfold oddExchange exchangeKernel kinetic reflected lightShift
  fun_prop

lemma light_price_bound {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000)) (p k : Momentum) :
    0 ≤ lightPrice b p k ∧ lightPrice b p k ≤ 23/1000*momentumDiagonal b p k := by
  have hp : 0 < heavyD b := lt_of_lt_of_le (by norm_num) (light_parameters hb).2.2.1
  have hd := diagonal_nonneg b p k
  have he := diagonal_y hb.1 (light_parameters hb).1 p k
  unfold lightPrice lightLimit
  refine ⟨by positivity, ?_⟩
  rcases hd.eq_or_lt with h|h
  · simp [← h]
  rw [div_le_iff₀ h]
  linarith

lemma price_integrable {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000))
    (p : Momentum) {u : Momentum → ℂ} (hu : Measurable u)
    (hi : Integrable (fun k => momentumDiagonal b p k*‖u k‖^2)) :
    Integrable (fun k => lightPrice b p k*‖u k‖^2) := by
  apply (hi.const_mul (23/1000:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold lightPrice momentumDiagonal
    fun_prop
  filter_upwards with k
  obtain ⟨hn,hp⟩ := light_price_bound hb p k
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ lightPrice b p k*‖u k‖^2),
      ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

theorem light_exchange_schur {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000))
    (p : Momentum) {u : Momentum → ℂ} (hu : Measurable u)
    (hi : Integrable (fun k => momentumDiagonal b p k*‖u k‖^2)) :
    Integrable (kernelForm (oddExchange b p) u) ∧
    (∫ z, ‖kernelForm (oddExchange b p) u z‖) ≤
      ∫ k, lightPrice b p k*‖u k‖^2 := by
  have h₀ := hb.1
  have h₁ := (light_parameters hb).1
  have hsymm (x y : Momentum) : oddExchange b p (x,y) = oddExchange b p (y,x) := by
    change (exchangeKernel _ _ _ _-exchangeKernel _ _ _ _)/2 = _
    unfold oddExchange
    dsimp only
    rw [← signed_reflection h₀ h₁,← signed_reflection h₀ h₁,lightSigned,lightSigned]
    exact light_odd_symm _ _ _ _
  have hne : ∀ᵐ x : Momentum, x ≠ 0 := by rw [ae_iff]; simp
  have hp : ∀ᵐ x : Momentum, 0 < invSquare x := by
    filter_upwards [hne] with x hx
    unfold invSquare
    positivity
  rw [Measure.volume_eq_prod Momentum Momentum]
  refine weighted_schur (odd_kernel_measurable b p) hsymm (w:=invSquare)
    (by unfold invSquare; fun_prop) hu (fun x => by unfold invSquare; positivity)
    hp ?_ (price_integrable hb p hu hi)
  filter_upwards [hne] with x hx
  have he : (fun y => |oddExchange b p (x,y)| * invSquare y) =
      fun y => |lightSigned b p x y| * invSquare y := by
    ext y
    rw [signed_reflection h₀ h₁]
    rfl
  have hh := light_row hb p x
  rw [he]
  rw [light_diagonal_identity h₀] at hh
  have hv : lightPrice b p x * invSquare x = lightLimit b / momentumDiagonal b p x := by
    rw [lightPrice,invSquare]
    have hn := norm_pos_iff.mpr hx
    by_cases ht : momentumDiagonal b p x = 0
    · simp [ht]
    field_simp
  rw [hv]
  exact hh

theorem critical_light_exchange {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (p : Momentum) {u : Momentum → ℂ} (hu : Measurable u)
    (hi : Integrable (fun k => momentumDiagonal (lightMass r) p k*‖u k‖^2)) :
    ‖∫ z, kernelForm (oddExchange (lightMass r) p) u z‖ ≤
      (23/1000)*∫ k, heavyD (lightMass r)*‖k‖^2/momentumDiagonal (lightMass r) p k*‖u k‖^2 := by
  have h := (light_exchange_schur (critical_light hr he) p hu hi).2
  apply ((norm_integral_le_integral_norm _).trans h).trans
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with k
  unfold lightPrice lightLimit
  ring

end
end Stability

