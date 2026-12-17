import Stability.AxialIntegral

/-! Compactification of the spectator radius with both endpoint
hyperplanes removed. The formula holds for the positive part of
a measurable density. -/
open Real Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 560000

def compactCoord (m L r : ℝ) := m/(m+L*r)
def inverseCoord (m L s : ℝ) := m*(1-s)/(L*s)
def densityJac (m L r : ℝ) := compactCoord m L r * L / (2*π*r^2*(m+L*r))
def densityPull (m L : ℝ) (f : Plane → ℝ) (x : Plane) :=
  densityJac m L x.1 * f (compactCoord m L x.1,x.2)
def stripIntegral (f : Plane → ℝ) :=
  ∫⁻ s in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (f (s,u))

variable {m L r s : ℝ}

lemma compact_range (hm : 0 < m) (hl : 0 < L) (hr : 0 < r) :
    compactCoord m L r ∈ Ioo (0:ℝ) 1 := by
  unfold compactCoord
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (mul_pos hl hr))⟩

lemma inverse_range (hm : 0 < m) (hl : 0 < L) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < inverseCoord m L s := by
  exact div_pos (mul_pos hm (sub_pos.mpr hs.2)) (mul_pos hl hs.1)

lemma inverse_sum (hm : 0 < m) (hl : 0 < L) (hs : s ∈ Ioo (0:ℝ) 1) :
    m+L*inverseCoord m L s = m/s := by
  have := hs.1
  unfold inverseCoord
  field_simp
  ring

lemma compact_inverse (hm : 0 < m) (hl : 0 < L) (hs : s ∈ Ioo (0:ℝ) 1) :
    compactCoord m L (inverseCoord m L s) = s := by
  rw [compactCoord,inverse_sum hm hl hs,div_div_eq_mul_div,mul_div_cancel_left₀ _ hm.ne']

lemma inverse_image (hm : 0 < m) (hl : 0 < L) :
    InjOn (inverseCoord m L) (Ioo 0 1) ∧ inverseCoord m L '' Ioo 0 1 = Ioi 0 := by
  constructor
  · intro x hx y hy he
    rw [← compact_inverse hm hl hx,he,compact_inverse hm hl hy]
  ext r
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact inverse_range hm hl hs
  intro hr
  change 0 < r at hr
  refine ⟨compactCoord m L r,compact_range hm hl hr,?_⟩
  unfold inverseCoord compactCoord
  field_simp
  ring

lemma inverse_deriv (hl : 0 < L) (m : ℝ) :
    ∀ s ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (inverseCoord m L)
      (-m/(L*s^2)) (Ioo 0 1) s := by
  intro s hs
  have hp := hs.1
  have h := ((((hasDerivAt_id' s).const_sub 1).const_mul m).div
    ((hasDerivAt_id' s).const_mul L) (mul_pos hl hp).ne')
  unfold inverseCoord
  convert h.hasDerivWithinAt using 1
  field_simp
  ring

lemma inverse_jac (hm : 0 < m) (hl : 0 < L) (hs : s ∈ Ioo (0:ℝ) 1) :
    |-m/(L*s^2)| * (2*π*inverseCoord m L s^2)*densityJac m L (inverseCoord m L s) = 1 := by
  have hp := hs.1
  have hr := inverse_range hm hl hs
  rw [neg_div,abs_neg,abs_of_pos (by positivity),densityJac,
    compact_inverse hm hl hs,inverse_sum hm hl hs]
  field_simp

theorem compact_lintegral {n : Momentum} (hn : ‖n‖ = 1)
    (hm : 0 < m) (hl : 0 < L) {f : Plane → ℝ} (hf : Measurable f) :
    (∫⁻ k : Momentum, ENNReal.ofReal (densityPull m L f (‖k‖,⟪n,k⟫/‖k‖))) =
      stripIntegral f := by
  have hd : Measurable (densityPull m L f) := by
    unfold densityPull densityJac compactCoord; fun_prop
  rw [axial_lintegral hn hd.ennreal_ofReal,← (inverse_image hm hl).2,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (inverse_deriv hl m) (inverse_image hm hl).1,stripIntegral]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  simp only [densityPull,compact_inverse hm hl hs,← ENNReal.ofReal_mul (by positivity :
    0 ≤ 2*π*inverseCoord m L s^2),← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← mul_assoc,← mul_assoc,inverse_jac hm hl hs,one_mul]

end
end Stability
