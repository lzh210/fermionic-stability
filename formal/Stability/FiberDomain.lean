import Stability.CenterReduction
import Stability.HeavyShift
import Stability.DoubleShift

/-! Common domain for the homogeneous exchange estimates in six
dimensions. The weight is the unshifted diagonal. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

def homD (b : ℝ) (q : Pair3) := momentumDiagonal b q.1 q.2
def cost6 (w : Pair3 → ℝ) (u : Charge) := ∫ q, w q*‖u q‖^2

structure BaseCharge (b : ℝ) (u : Pair3 → ℂ) : Prop where
  meas : Measurable u
  finite : Integrable (diagonalDensity b u)

lemma homD_measurable (b : ℝ) : Measurable (homD b) := by
  unfold homD momentumDiagonal
  fun_prop

lemma homD_nonneg (b : ℝ) (q : Pair3) : 0 ≤ homD b q := Real.sqrt_nonneg _

lemma homD_ae_positive {b : ℝ} (hb : 0 < b) (ha : b < 1) :
    ∀ᵐ q, 0 < homD b q := by
  rw [Measure.volume_eq_prod]
  have ht := sub_pos.mpr ha
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero] with q hq
  unfold homD momentumDiagonal
  positivity

lemma homD_flip (b : ℝ) (q : Pair3) : homD (1-b) q.swap = homD b q :=
  (diagonal_flip b q.1 q.2).symm

lemma cost6_flip (w : Pair3 → ℝ) (u : Charge) :
    cost6 (w ∘ Prod.swap) (u ∘ Prod.swap) = cost6 w u := by
  unfold cost6
  rw [Measure.volume_eq_prod]
  exact integral_prod_swap (fun q => w q*‖u q‖^2)

lemma internal_to_base {b σ : ℝ} (hs : 0 ≤ σ) {u : Pair3 → ℂ} (hu : Measurable u)
    (hi : Integrable (internalDiagonal b σ u)) : BaseCharge b u := by
  refine ⟨hu,?_⟩
  apply hi.mono' ((homD_measurable b).mul (hu.norm.pow_const 2)).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (homD_nonneg b q) (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [internalD,Real.le_sqrt (homD_nonneg b q) (by positivity)]
  exact le_add_of_nonneg_right hs

lemma internal_L2 {b σ : ℝ} (hs : 0 < σ) {u : Pair3 → ℂ} (hu : Measurable u)
    (hi : Integrable (internalDiagonal b σ u)) : Integrable (fun q => ‖u q‖^2) := by
  apply (hi.const_mul (√σ)⁻¹).mono' (hu.norm.pow_const _).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),internalDiagonal,← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul,internalD]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma base_flip {b : ℝ} {u : Pair3 → ℂ} (hu : BaseCharge b u) :
    BaseCharge (1-b) (u ∘ Prod.swap) := by
  refine ⟨hu.meas.comp measurable_swap,?_⟩
  have hi := hu.finite
  rw [Measure.volume_eq_prod] at hi ⊢
  apply hi.swap.congr
  filter_upwards with q
  simp only [diagonalDensity,Prod.swap,Function.comp_apply,diagonal_flip b q.2 q.1]

lemma base_line {b : ℝ} {u : Pair3 → ℂ} (hu : BaseCharge b u) :
    ∀ᵐ k : Momentum, Integrable (fun y => momentumDiagonal b k y*‖u (k,y)‖^2) := by
  have hi := hu.finite
  rw [Measure.volume_eq_prod] at hi
  exact hi.prod_right_ae

lemma dominated_density {b : ℝ} {u : Pair3 → ℂ} (hu : BaseCharge b u) {w : Pair3 → ℝ}
    (hw : Measurable w) (h : ∀ᵐ q, |w q| ≤ homD b q) :
    Integrable (fun q => w q*‖u q‖^2) := by
  apply hu.finite.mono' (hw.mul (hu.meas.norm.pow_const 2)).aestronglyMeasurable
  filter_upwards [h] with q hq
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖u q‖)]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)

lemma norm_fiber {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {f : X × Y → ℝ} (hi : Integrable f) :
    Integrable (fun x => ∫ y, f (x,y)) ∧ (∫ x, ∫ y, f (x,y)) = ∫ q, f q := by
  rw [Measure.volume_eq_prod] at hi ⊢
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

lemma integral_fiber_bound {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    {g : X → ℝ} (hg : Measurable g) {f : X × Y → ℝ} (hi : Integrable f)
    (hb : ∀ᵐ x, |g x| ≤ ∫ y, f (x,y)) :
    Integrable g ∧ (∫ x, g x) ≤ ∫ p, f p := by
  obtain ⟨hj,hv⟩ := norm_fiber hi
  have hh := hj.mono' hg.aestronglyMeasurable hb
  exact ⟨hh,(integral_mono_ae hh hj (hb.mono fun _ h => (le_abs_self _).trans h)).trans_eq hv⟩

end
end Stability
