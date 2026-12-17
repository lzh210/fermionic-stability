import Stability.SchurIdentity
import Stability.Resolvent

/-! Completion of the double-exchange square, with all absolute
integrability statements derived from the weighted diagonal integral. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 1200000

def pairKernel (ω : ℝ) (p : Momentum × Momentum) :=
  1/(2*π^2*(‖p.1‖^2+‖p.2‖^2+2*ω^2))

def pairWeight (ω : ℝ) (x : Momentum) := 1/(‖x‖^2+ω^2)
def pairDiagonal (ω : ℝ) (x : Momentum) := √(‖x‖^2+2*ω^2)
def pairRow (ω : ℝ) (x : Momentum) := pairDiagonal ω x - ω

lemma pair_diagonal_sq (ω : ℝ) (x : Momentum) :
    pairDiagonal ω x ^ 2 = ‖x‖^2+2*ω^2 :=
  Real.sq_sqrt (by positivity)

lemma pair_diagonal_lower (ω : ℝ) (x : Momentum) :
    ω ≤ pairDiagonal ω x := by
  have h : 0 ≤ pairDiagonal ω x := Real.sqrt_nonneg _
  nlinarith [pair_diagonal_sq ω x, sq_nonneg ‖x‖]

lemma pair_kernel_nonneg (ω : ℝ) (p : Momentum × Momentum) : 0 ≤ pairKernel ω p := by
  unfold pairKernel
  positivity

lemma pair_weight_nonneg (ω : ℝ) (p : Momentum) : 0 ≤ pairWeight ω p := by
  unfold pairWeight
  positivity


theorem pair_exact_row {ω : ℝ} (hω : 0 ≤ ω) :
    ExactRow volume (pairKernel ω) (pairWeight ω) (pairRow ω) := by
  refine ⟨?_,?_,?_,pair_kernel_nonneg ω,pair_weight_nonneg ω,?_,?_⟩
  · unfold pairKernel; fun_prop
  · unfold pairWeight; fun_prop
  · intro x y; simp only [pairKernel,add_comm (‖x‖^2) (‖y‖^2)]
  · filter_upwards [momentum_ne_zero] with x hx
    unfold pairWeight
    positivity
  filter_upwards [momentum_ne_zero] with x hx
  have hp : 0 < pairDiagonal ω x := by unfold pairDiagonal; positivity
  have he : (fun y => |pairKernel ω (x,y)| * pairWeight ω y) =
      fun y => 1/(2*π^2)*resolventProduct ω (pairDiagonal ω x) y := by
    funext y
    rw [abs_of_nonneg (pair_kernel_nonneg _ _)]
    simp only [pairKernel,pairWeight,resolventProduct,pair_diagonal_sq]
    rw [show ‖x‖^2+‖y‖^2+2*ω^2 = ‖y‖^2+(‖x‖^2+2*ω^2) by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  obtain ⟨hi,hv⟩ := resolvent_integral hω hp
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hv]
  unfold pairRow pairWeight
  field_simp
  nlinarith [pair_diagonal_sq ω x]

def pairDensity (ω : ℝ) (u : Momentum → ℂ) (x : Momentum) :=
  pairDiagonal ω x*‖u x‖^2

def omegaDensity (ω : ℝ) (u : Momentum → ℂ) (x : Momentum) := ω*‖u x‖^2

lemma omega_integrable {ω : ℝ} (hω : 0 ≤ ω) {u : Momentum → ℂ} (hu : Measurable u)
    (hi : Integrable (pairDensity ω u)) : Integrable (omegaDensity ω u) := by
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable
    unfold omegaDensity; fun_prop
  filter_upwards with x
  unfold omegaDensity pairDensity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ω*‖u x‖^2)]
  exact mul_le_mul_of_nonneg_right (pair_diagonal_lower ω x) (by positivity)

lemma pair_row_integral {ω : ℝ} (hω : 0 ≤ ω) {u : Momentum → ℂ} (hu : Measurable u)
    (hi : Integrable (pairDensity ω u)) :
    Integrable (fun x => pairRow ω x*‖u x‖^2) ∧
    (∫ x, pairRow ω x*‖u x‖^2) = (∫ x, pairDensity ω u x) - ∫ x, omegaDensity ω u x := by
  simp only [pairRow,sub_mul]
  have hh := omega_integrable hω hu hi
  exact ⟨hi.sub hh,integral_sub hi hh⟩

theorem pair_square {ω : ℝ} (hω : 0 ≤ ω) {u v : Momentum → ℂ}
    (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (pairDensity ω u)) (hj : Integrable (pairDensity ω v)) :
    Integrable (mixedPair (pairKernel ω) u v) ∧
    Integrable (schurRemainder (pairKernel ω) (pairWeight ω) u v) ∧
    ((∫ x, pairDensity ω u x)+(∫ x, pairDensity ω v x))/2 -
      (∫ p, mixedPair (pairKernel ω) u v p) =
    ((∫ x, omegaDensity ω u x)+(∫ x, omegaDensity ω v x))/2 +
      (∫ p, schurRemainder (pairKernel ω) (pairWeight ω) u v p) := by
  obtain ⟨ha,hb⟩ := pair_row_integral hω hu hi
  obtain ⟨hc,hd⟩ := pair_row_integral hω hv hj
  obtain ⟨hf,hg,he⟩ := exact_schur (pair_exact_row hω) hu hv ha hc
  rw [Measure.volume_eq_prod Momentum Momentum]
  refine ⟨hf,hg,?_⟩
  rw [he,hb,hd]
  ring


lemma pair_remainder_nonneg (ω : ℝ) (u v : Momentum → ℂ) (p : Momentum × Momentum) :
    0 ≤ schurRemainder (pairKernel ω) (pairWeight ω) u v p := by
  have := pair_kernel_nonneg ω p
  have := pair_weight_nonneg ω p.1
  have := pair_weight_nonneg ω p.2
  unfold schurRemainder mixedCost
  positivity

theorem pair_mixed_bound {ω : ℝ} (hω : 0 ≤ ω) {u v : Momentum → ℂ}
    (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (pairDensity ω u)) (hj : Integrable (pairDensity ω v)) :
    Integrable (mixedPair (pairKernel ω) u v) ∧
    (∫ p, ‖mixedPair (pairKernel ω) u v p‖) ≤
      ((∫ x, pairDensity ω u x)+(∫ x, pairDensity ω v x))/2 := by
  have hh := (pair_square hω hu hv hi hj).1
  refine ⟨hh,?_⟩
  obtain ⟨ha,hb⟩ := pair_row_integral hω hu hi
  obtain ⟨hc,hd⟩ := pair_row_integral hω hv hj
  obtain ⟨hf,hg⟩ := schur_average_integral (pair_exact_row hω) hu hv ha hc
  rw [Measure.volume_eq_prod Momentum Momentum] at hh ⊢
  apply (integral_mono_ae hh.norm hf (mixed_domination (pair_exact_row hω) u v)).trans
  rw [hg,hb,hd]
  have hn (w : Momentum → ℂ) : 0 ≤ ∫ x, omegaDensity ω w x :=
    integral_nonneg (fun x => by unfold omegaDensity; positivity)
  linarith [hn u,hn v]

end
end Stability
