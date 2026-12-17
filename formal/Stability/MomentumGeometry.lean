import Stability.LightRow

/-! Coordinate identities in Euclidean three-space. The pair with the
given spectator p has kinetic coefficient 1-b for the exchanged species.
Thus b is small in the light chart. These identities work in both charts. -/
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 1500000

def momentumDiagonal (b : ℝ) (p k : Momentum) :=
  √(b*‖p‖^2 + (1-b)*‖k‖^2 + b*(1-b)*‖p+k‖^2)

def kinetic (b : ℝ) (p k k' : Momentum) :=
  (1-b)*(‖k‖^2+‖k'‖^2)+b*(‖p‖^2+‖p+k+k'‖^2)

def exchangeKernel (b : ℝ) (p k k' : Momentum) :=
  1/(2*π^2*kinetic b p k k')

def reflected (b : ℝ) (p k : Momentum) := -(k+lightShift b p)-lightShift b p

theorem light_diagonal_identity {b : ℝ} (hb : 0 < b) (p k : Momentum) :
    lightEnergy b p k = momentumDiagonal b p k := by
  have hp : 0 ≤ b/(1+b) := by positivity
  unfold lightEnergy lightDiag lightShift lightOffset momentumDiagonal
  congr 1
  rw [norm_add_sq_real,norm_add_sq_real,norm_smul,Real.norm_of_nonneg hp,
    real_inner_smul_right,real_inner_comm p k]
  field_simp
  ring

lemma diagonal_flip (b : ℝ) (p k : Momentum) :
    momentumDiagonal b p k = momentumDiagonal (1-b) k p := by
  unfold momentumDiagonal
  rw [add_comm k p]
  congr 1
  ring

lemma momentum_diagonal_sq {b : ℝ} (hb : 0 < b) (hb' : b < 1) (p k : Momentum) :
    (momentumDiagonal b p k)^2 =
      b*‖p‖^2 + (1-b)*‖k‖^2 + b*(1-b)*‖p+k‖^2 := by
  have := sub_pos.mpr hb'
  exact Real.sq_sqrt (by positivity)

lemma diagonal_nonneg (b : ℝ) (p k : Momentum) : 0 ≤ momentumDiagonal b p k :=
  Real.sqrt_nonneg _

lemma diagonal_y {b : ℝ} (hb : 0 < b) (hb' : b < 1) (p k : Momentum) :
    heavyD b * ‖k‖^2 ≤ (momentumDiagonal b p k)^2 := by
  have hp := sub_pos.mpr hb'
  have hq : 0 < 1-(1-b)^2 := by nlinarith
  have he : heavyD b * ‖k‖^2 = lightOffset (1-b) k := by
    unfold heavyD lightOffset
    rw [show 2-b=1+(1-b) by ring]
    ring
  rw [diagonal_flip,← light_diagonal_identity hp,lightEnergy,lightDiag,he]
  have hl : 0 ≤ lightOffset (1-b) k := by unfold lightOffset; positivity
  rw [Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

lemma kinetic_identity {b : ℝ} (hb : 0 < b) (p k k' : Momentum) :
    let y := k+lightShift b p
    let z := k'+lightShift b p
    kinetic b p k k' = ‖y‖^2+lightOffset b p+‖z‖^2+2*b*⟪y,z⟫ := by
  have hp : 0 ≤ b/(1+b) := by positivity
  dsimp [kinetic,lightShift,lightOffset]
  simp only [norm_add_sq_real,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg hp,
    real_inner_comm p k,real_inner_comm p k']
  field_simp
  ring

lemma kinetic_pos {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (p k : Momentum) {k' : Momentum} (h : 0 < ‖p‖^2+‖k‖^2+‖k'‖^2) :
    0 < kinetic b p k k' := by
  have hp := sub_pos.mpr hb'
  unfold kinetic
  rcases lt_or_ge 0 ‖p‖ with h₁|h₁
  · positivity
  have hz := le_antisymm h₁ (norm_nonneg _)
  have ht : 0 < ‖k‖^2+‖k'‖^2 := by nlinarith
  positivity

lemma signed_reflection {b : ℝ} (hb : 0 < b) (hb' : b < 1) (p k k' : Momentum) :
    lightSigned b p k k' =
      (exchangeKernel b p k (reflected b p k')-exchangeKernel b p k k')/2 := by
  let y := k+lightShift b p
  let z := k'+lightShift b p
  let s := ‖y‖^2+lightOffset b p+‖z‖^2
  let t := 2*b*⟪y,z⟫
  have hm : 0 ≤ lightOffset b p := by unfold lightOffset; positivity
  have hz : reflected b p k'+lightShift b p = -z := sub_add_cancel _ _
  have he : kinetic b p k (reflected b p k') = s-t := by
    rw [kinetic_identity hb]
    rw [hz,norm_neg,inner_neg_right]
    dsimp only [s,t,y]
    ring
  have hf : kinetic b p k k' = s+t := kinetic_identity hb p k k'
  have hv : 2*|⟪y,z⟫| ≤ s := by
    unfold s
    nlinarith [abs_real_inner_le_norm y z,sq_nonneg (‖y‖-‖z‖)]
  have hs : 0 ≤ s := by unfold s; positivity
  unfold exchangeKernel
  rw [he,hf]
  change b*⟪y,z⟫/(π^2*(s^2-4*b^2*⟪y,z⟫^2)) = _
  rcases hs.eq_or_lt with h|h
  · have hi : ⟪y,z⟫ = 0 := abs_eq_zero.mp (by linarith [abs_nonneg ⟪y,z⟫])
    simp [← h,t,hi]
  have ht : |t| < s := by
    rw [show t = 2*b*⟪y,z⟫ from rfl,abs_mul,abs_of_pos (by positivity : 0 < 2*b)]
    nlinarith [mul_le_mul_of_nonneg_left hv hb.le]
  have hp : 0 < s-t := by linarith [(abs_lt.mp ht).2]
  have hq : 0 < s+t := by linarith [(abs_lt.mp ht).1]
  rw [show s^2-4*b^2*⟪y,z⟫^2=(s-t)*(s+t) by unfold t; ring]
  field_simp
  unfold t
  ring

end
end Stability

