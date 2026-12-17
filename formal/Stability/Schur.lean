import Stability.Plane

/-! Weighted Schur estimate for a symmetric measurable integral kernel and
complex charges. The weight may vanish on a null set. The theorem also
proves absolute integrability under the diagonal form hypothesis. -/
open Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 1000000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def schurPart (K : X × X → ℝ) (w : X → ℝ) (u : X → ℂ) (p : X × X) : ℝ :=
  (‖u p.1‖^2/w p.1) * (|K p| * w p.2)

def kernelForm (K : X × X → ℝ) (u : X → ℂ) (p : X × X) :=
  conj (u p.1) * ((K p : ℂ) * u p.2)

omit [MeasurableSpace X] in
lemma schur_part_nonneg {K : X × X → ℝ} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (u : X → ℂ) (p : X × X) : 0 ≤ schurPart K w u p := by
  have := hw p.1
  have := hw p.2
  unfold schurPart
  positivity

lemma schur_part_bound {K : X × X → ℝ} {w r : X → ℝ} {u : X → ℂ}
    (hK : Measurable K) (hw : Measurable w) (hu : Measurable u)
    (hn : ∀ x, 0 ≤ w x) (hp : ∀ᵐ x ∂μ, 0 < w x)
    (hr : ∀ᵐ x ∂μ, Integrable (fun y => |K (x,y)| * w y) μ ∧
      (∫ y, |K (x,y)| * w y ∂μ) ≤ r x*w x)
    (hi : Integrable (fun x => r x*‖u x‖^2) μ) :
    Integrable (schurPart K w u) (μ.prod μ) ∧
    (∫ p, schurPart K w u p ∂μ.prod μ) ≤ ∫ x, r x*‖u x‖^2 ∂μ := by
  let A := schurPart K w u
  have hm : Measurable A := by unfold A schurPart; fun_prop
  have hh : ∀ᵐ x ∂μ, Integrable (fun y => A (x,y)) μ ∧
      (∫ y, A (x,y) ∂μ) ≤ r x*‖u x‖^2 := by
    filter_upwards [hp,hr] with x hx hf
    refine ⟨hf.1.const_mul (‖u x‖^2/w x), ?_⟩
    dsimp [A,schurPart]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hf.2 (by positivity)).trans
      (le_of_eq (by field_simp))
  have hg : Integrable (fun x => ∫ y, A (x,y) ∂μ) μ := by
    apply hi.mono' (hm.aestronglyMeasurable.integral_prod_right' (ν:=μ))
    filter_upwards [hh] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg
      (fun y => schur_part_nonneg (K:=K) hn u (x,y)))]
    exact hx.2
  have ha : Integrable A (μ.prod μ) :=
    prod_nonneg_integrable (f := fun x y => A (x,y)) hm
      (Eventually.of_forall fun x y => schur_part_nonneg hn u (x,y))
      (hh.mono fun _ hx => hx.1) hg
  refine ⟨ha,?_⟩
  rw [integral_prod _ ha]
  exact integral_mono_ae hg hi (hh.mono fun _ hx => hx.2)

lemma schur_am_gm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y c : ℝ) (hc : 0 ≤ c) :
    x*(c*y) ≤ (x^2/a*(c*b) + y^2/b*(c*a))/2 := by
  field_simp
  linarith [mul_nonneg hc (sq_nonneg (b*x-a*y))]

theorem weighted_schur {K : X × X → ℝ} {w r : X → ℝ} {u : X → ℂ}
    (hK : Measurable K) (hs : ∀ x y, K (x,y) = K (y,x))
    (hw : Measurable w) (hu : Measurable u)
    (hn : ∀ x, 0 ≤ w x) (hp : ∀ᵐ x ∂μ, 0 < w x)
    (hr : ∀ᵐ x ∂μ, Integrable (fun y => |K (x,y)| * w y) μ ∧
      (∫ y, |K (x,y)| * w y ∂μ) ≤ r x*w x)
    (hi : Integrable (fun x => r x*‖u x‖^2) μ) :
    Integrable (kernelForm K u) (μ.prod μ) ∧
    (∫ p, ‖kernelForm K u p‖ ∂μ.prod μ) ≤ ∫ x, r x*‖u x‖^2 ∂μ := by
  let A := schurPart K w u
  have ha := schur_part_bound hK hw hu hn hp hr hi
  let B := fun p => (A p + A p.swap)/2
  have hb : Integrable B (μ.prod μ) := (ha.1.add ha.1.swap).div_const _
  have hle : ∀ᵐ p ∂μ.prod μ, ‖kernelForm K u p‖ ≤ B p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae hp] with p h₁ h₂
    rcases p with ⟨x,y⟩
    dsimp only [B,A,kernelForm,schurPart,Prod.swap]
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,← hs x y]
    exact schur_am_gm h₁ h₂ _ _ _ (abs_nonneg _)
  have hm : Measurable (kernelForm K u) := by unfold kernelForm; fun_prop
  have hf := hb.mono' hm.aestronglyMeasurable hle
  refine ⟨hf,(integral_mono_ae hf.norm hb hle).trans ?_⟩
  dsimp only [B]
  rw [integral_div,integral_add (f:=A) (g:=fun p => A p.swap) ha.1 ha.1.swap,integral_prod_swap]
  unfold A
  linarith [ha.2]

end
end Stability

