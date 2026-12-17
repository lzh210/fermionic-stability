import Stability.Schur

/-! Exact Schur remainder. The two inputs need not coincide, as the
center momentum changes sign in double exchange. -/
open Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section

def mixedCost (k a b : ℝ) (x y : ℂ) :=
  k*a*b/2 * ‖a⁻¹ • x - b⁻¹ • y‖^2

lemma mixed_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℂ) (k : ℝ) :
    mixedCost k a b x y =
    (‖x‖^2/a*(k*b)+‖y‖^2/b*(k*a))/2 - k*(x*conj y).re := by
  rw [mixedCost,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le),Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp

variable {X : Type*}
def mixedPair (K : X × X → ℝ) (u v : X → ℂ) (p : X × X) :=
  K p*(u p.1*conj (v p.2)).re

def schurRemainder (K : X × X → ℝ) (w : X → ℝ) (u v : X → ℂ) (p : X × X) :=
  mixedCost (K p) (w p.1) (w p.2) (u p.1) (v p.2)

variable [MeasurableSpace X] {μ : Measure X} [SFinite μ]
structure ExactRow (μ : Measure X) [SFinite μ] (K : X × X → ℝ) (w r : X → ℝ) : Prop where
  kernel : Measurable K
  weight : Measurable w
  symm : ∀ x y, K (x,y) = K (y,x)
  nonneg : ∀ p, 0 ≤ K p
  wnonneg : ∀ x, 0 ≤ w x
  positive : ∀ᵐ x ∂μ, 0 < w x
  row : ∀ᵐ x ∂μ, Integrable (fun y => |K (x,y)| * w y) μ ∧
      (∫ y, |K (x,y)| * w y ∂μ) = r x*w x

variable {K : X × X → ℝ} {w r : X → ℝ} {u v : X → ℂ}

theorem schur_exact_part (h : ExactRow μ K w r) (hu : Measurable u)
    (hi : Integrable (fun x => r x*‖u x‖^2) μ) :
    Integrable (schurPart K w u) (μ.prod μ) ∧
    (∫ p, schurPart K w u p ∂μ.prod μ) = ∫ x, r x*‖u x‖^2 ∂μ := by
  have hh := (schur_part_bound h.kernel h.weight hu h.wnonneg h.positive
    (h.row.mono fun _ hx => ⟨hx.1,hx.2.le⟩) hi).1
  refine ⟨hh,?_⟩
  rw [integral_prod _ hh]
  apply integral_congr_ae
  filter_upwards [h.row,h.positive] with x hx hp
  dsimp only [schurPart]
  rw [integral_const_mul,hx.2]
  field_simp


def schurAverage (K : X × X → ℝ) (w : X → ℝ) (u v : X → ℂ) (p : X × X) :=
  (schurPart K w u p + schurPart K w v p.swap)/2

set_option maxHeartbeats 400000

theorem schur_average_integral (h : ExactRow μ K w r) (hu : Measurable u)
    (hv : Measurable v) (hi : Integrable (fun x => r x*‖u x‖^2) μ)
    (hj : Integrable (fun x => r x*‖v x‖^2) μ) :
    Integrable (schurAverage K w u v) (μ.prod μ) ∧
    (∫ p, schurAverage K w u v p ∂μ.prod μ) =
      ((∫ x, r x*‖u x‖^2 ∂μ)+(∫ x, r x*‖v x‖^2 ∂μ))/2 := by
  have h₁ := schur_exact_part h hu hi
  have h₂ := schur_exact_part h hv hj
  refine ⟨(h₁.1.add h₂.1.swap).div_const _,?_⟩
  unfold schurAverage
  rw [integral_div,integral_add (f:=schurPart K w u) (g:=fun p => schurPart K w v p.swap)
    h₁.1 h₂.1.swap,integral_prod_swap,h₁.2,h₂.2]

lemma mixed_domination (h : ExactRow μ K w r) (u v : X → ℂ) :
    ∀ᵐ p ∂μ.prod μ, ‖mixedPair K u v p‖ ≤ schurAverage K w u v p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.positive,
    Measure.quasiMeasurePreserving_snd.ae h.positive] with p hp hq
  rcases p with ⟨x,y⟩
  dsimp only [mixedPair,schurAverage,schurPart,Prod.swap]
  rw [Real.norm_eq_abs,abs_mul,← h.symm x y]
  have hr := Complex.abs_re_le_norm (u x*conj (v y))
  rw [norm_mul,Complex.norm_conj] at hr
  apply (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans
  rw [mul_left_comm]
  exact schur_am_gm hp hq _ _ _ (abs_nonneg _)

lemma schur_identity_ae (h : ExactRow μ K w r) (u v : X → ℂ) :
    schurRemainder K w u v =ᵐ[μ.prod μ]
      (fun p => schurAverage K w u v p - mixedPair K u v p) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.positive,
    Measure.quasiMeasurePreserving_snd.ae h.positive] with p hp hq
  rcases p with ⟨x,y⟩
  dsimp only [schurRemainder,schurAverage,mixedPair,schurPart,Prod.swap]
  rw [← h.symm x y,abs_of_nonneg (h.nonneg (x,y))]
  exact mixed_identity hp hq _ _ _

theorem exact_schur (h : ExactRow μ K w r) (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun x => r x*‖u x‖^2) μ)
    (hj : Integrable (fun x => r x*‖v x‖^2) μ) :
    Integrable (mixedPair K u v) (μ.prod μ) ∧
    Integrable (schurRemainder K w u v) (μ.prod μ) ∧
    (∫ p, schurRemainder K w u v p ∂μ.prod μ) =
      ((∫ x, r x*‖u x‖^2 ∂μ)+(∫ x, r x*‖v x‖^2 ∂μ))/2 -
      (∫ p, mixedPair K u v p ∂μ.prod μ) := by
  obtain ⟨ha,hI⟩ := schur_average_integral h hu hv hi hj
  have hb : Integrable (mixedPair K u v) (μ.prod μ) := by
    apply ha.mono' _ (mixed_domination h u v)
    have hm := h.kernel
    apply Measurable.aestronglyMeasurable
    unfold mixedPair
    fun_prop
  have he := schur_identity_ae h u v
  refine ⟨hb,(ha.sub hb).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub ha hb,hI]

end
end Stability
