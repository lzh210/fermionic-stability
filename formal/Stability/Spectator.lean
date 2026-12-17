import Stability.FiberDomain

/-! The one-spectator coordinates for either species. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 660000

def spectatorLine (a : ℝ) (u : Charge) (k x : Momentum) := u (k,x-lightShift a k)
def oddLine (a : ℝ) (u : Charge) (k : Momentum) :=
  oddValue a (lightOffset a k) (spectatorLine a u k)
def oddInternal (a : ℝ) (u : Charge) := ∫ k, oddLine a u k
def spectatorEnergy (a : ℝ) (q : Pair3) := bareD a (q.2+lightShift a q.1)

variable {a σ : ℝ} {u : Pair3 → ℂ}

lemma light_offset_nonneg (ha : 0 < a) (k : Momentum) : 0 ≤ lightOffset a k := by
  unfold lightOffset
  positivity

lemma shifted_D (ha : 0 < a) (k x : Momentum) :
    singleD a (lightOffset a k) (x+lightShift a k) = momentumDiagonal a k x :=
  light_diagonal_identity ha k x

lemma shifted_bare (ha : 0 < a) (hb : a < 1) (q : Pair3) :
    spectatorEnergy a q ≤ homD a q := by
  rw [spectatorEnergy,homD,← shifted_D ha]
  exact bare_to_single_D ha hb (light_offset_nonneg ha _) _

lemma shifted_light_squares (ha : 0 < a) (hb : a < 1) (q : Pair3) :
    (homD a q)^2 = (spectatorEnergy a q)^2 + lightOffset a q.1 := by
  have hp : 0 < 1-a^2 := by nlinarith
  have hh := light_offset_nonneg ha q.1
  rw [homD,← shifted_D ha,singleD,Real.sq_sqrt (by positivity),spectatorEnergy,
    bareD,mul_pow,Real.sq_sqrt hp.le]

lemma spectator_meas (a : ℝ) (hu : Measurable u) (k : Momentum) :
    Measurable (spectatorLine a u k) := by
  unfold spectatorLine; exact hu.comp (measurable_const.prodMk (measurable_id.sub_const _))

lemma spectator_D_integral (ha : 0 < a) (u : Charge) (k : Momentum) :
    (∫ x, singleD a (lightOffset a k) x*‖spectatorLine a u k x‖^2) =
      ∫ p, diagonalDensity a u (k,p) := by
  rw [← integral_add_right_eq_self
    (fun x => singleD a (lightOffset a k) x*‖spectatorLine a u k x‖^2) (lightShift a k)]
  simp only [shifted_D ha,spectatorLine,add_sub_cancel_right,diagonalDensity]

lemma line_bare_estimate (ha : 0 < a) (hb : a < 1) (k : Momentum)
    (hu : Measurable u) (hi : Integrable (fun x => singleD a (lightOffset a k) x *
      ‖spectatorLine a u k x‖^2)) :
    SingleDomain (spectatorLine a u k) ∧
    (∫ x, ‖x‖*‖spectatorLine a u k x‖^2) ≤ (√(1-a^2))⁻¹ * ∫ p, diagonalDensity a u (k,p) := by
  have hm := spectator_meas a hu k
  have hp : 0 < 1-a^2 := by nlinarith
  have he (x : Momentum) : ‖x‖*‖spectatorLine a u k x‖^2 ≤
      (√(1-a^2))⁻¹ * (singleD a (lightOffset a k) x * ‖spectatorLine a u k x‖^2) := by
    rw [← mul_assoc,inv_mul_eq_div]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact bare_to_single_D ha hb (light_offset_nonneg ha k) x
  have hj : Integrable (fun x => ‖x‖*‖spectatorLine a u k x‖^2) := by
    apply (hi.const_mul _).mono' (measurable_norm.mul (hm.norm.pow_const _)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x‖*‖spectatorLine a u k x‖^2)]
    exact he x
  rw [← spectator_D_integral ha,← integral_const_mul]
  exact ⟨⟨hm,hj⟩,integral_mono hj (hi.const_mul _) he⟩

lemma spectator_good (ha : 0 < a) (hb : a < 1) (hu : BaseCharge a u) :
    ∀ᵐ k, Integrable (fun x => singleD a (lightOffset a k) x * ‖spectatorLine a u k x‖^2) ∧
      SingleDomain (spectatorLine a u k) ∧
      (∫ x, ‖x‖*‖spectatorLine a u k x‖^2) ≤ (√(1-a^2))⁻¹ * ∫ p, diagonalDensity a u (k,p) := by
  filter_upwards [base_line hu] with k hk
  have h : Integrable (fun x => singleD a (lightOffset a k) x * ‖spectatorLine a u k x‖^2) := by
    apply (hk.comp_sub_right (lightShift a k)).congr
    filter_upwards with x
    rw [← shifted_D ha,sub_add_cancel,spectatorLine]
  exact ⟨h,line_bare_estimate ha hb k hu.meas h⟩

lemma odd_line_measurable (a : ℝ) (hu : Measurable u) : Measurable (oddLine a u) := by
  have hi : Measurable (fun p : Momentum × Pair3 => kernelForm
      (oddSingle a (lightOffset a p.1)) (spectatorLine a u p.1) p.2) := by
    unfold kernelForm oddSingle reflectedKernel singleKernel singleSquare lightOffset spectatorLine lightShift
    simp only [inversion_apply]
    fun_prop
  exact Complex.measurable_re.comp
    (hi.stronglyMeasurable.integral_prod_right' (ν:=volume.prod volume)).measurable

lemma odd_line_nonneg (ha : 0 < a) (hb : a < 1) (hu : BaseCharge a u) :
    ∀ᵐ k, 0 ≤ oddLine a u k := by
  filter_upwards [spectator_good ha hb hu] with k hk
  simpa only [oddLine,add_zero] using
    (odd_value_order ha hb (light_offset_nonneg ha k) hk.2.1 (le_refl (0:ℝ))).1

end
end Stability
