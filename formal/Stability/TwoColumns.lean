import Stability.PointGram

/-! Two evaluations with arbitrary real coefficients. Both cross
terms are retained in the Cauchy bounds. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def twoGram (a b A B C : ℝ) := a^2*A+2*a*b*B+b^2*C

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {u : X → ℂ}

lemma column_square (a b : ℝ)
    (h₁ : Integrable (fun x => f x*f x) μ)
    (h₂ : Integrable (fun x => f x*g x) μ)
    (h₃ : Integrable (fun x => g x*g x) μ) :
    Integrable (fun x => (a*f x+b*g x)^2) μ ∧
    (∫ x, (a*f x+b*g x)^2 ∂μ) =
      twoGram a b (∫ x, f x*f x ∂μ) (∫ x, f x*g x ∂μ) (∫ x, g x*g x ∂μ) := by
  have he : (fun x => (a*f x+b*g x)^2) =
      ((fun x => a^2*(f x*f x))+(fun x => 2*a*b*(f x*g x))+(fun x => b^2*(g x*g x))) := by
    funext x; simp only [Pi.add_apply]; ring
  have hi := h₁.const_mul (a^2)
  have hj := h₂.const_mul (2*a*b)
  have hk := h₃.const_mul (b^2)
  rw [he]
  refine ⟨(hi.add hj).add hk,?_⟩
  rw [integral_add' (hi.add hj) hk,integral_add' hi hj]
  simp only [integral_const_mul,twoGram]

lemma column_bound (a b : ℝ) (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (h₁ : Integrable (fun x => f x*f x) μ)
    (h₂ : Integrable (fun x => f x*g x) μ)
    (h₃ : Integrable (fun x => g x*g x) μ)
    (hi : Integrable (fun x => f x • u x) μ)
    (hj : Integrable (fun x => g x • u x) μ)
    (hk : Integrable (fun x => ‖u x‖^2) μ) :
    0 ≤ twoGram a b (∫ x, f x*f x ∂μ) (∫ x, f x*g x ∂μ) (∫ x, g x*g x ∂μ) ∧
    ‖a • (∫ x, f x • u x ∂μ) + b • (∫ x, g x • u x ∂μ)‖^2 ≤
      twoGram a b (∫ x, f x*f x ∂μ) (∫ x, f x*g x ∂μ) (∫ x, g x*g x ∂μ) *
        (∫ x, ‖u x‖^2 ∂μ) := by
  obtain ⟨h,hv⟩ := column_square a b h₁ h₂ h₃
  rw [← hv]
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  have hq := (integral_product (g:=fun x => a*f x+b*g x) (by fun_prop)
    hu.aestronglyMeasurable h hk).2
  simp_rw [add_smul,← smul_smul] at hq
  rw [integral_add (hi.fun_smul a) (hj.fun_smul b),integral_smul,integral_smul] at hq
  exact hq

def columnKernel (ω : ℝ) (x y : Momentum) :=
  1/(2*π^2*(pairDiagonal ω x + pairDiagonal ω y))

variable {ω : ℝ} {v : Momentum → ℂ}

theorem heat_evaluation (hω : 0 < ω) (hv : PairSlice ω v) (a b : ℝ) (x y : Momentum) :
    let M := twoGram a b (pairKernel ω (x,x)) (pairKernel ω (x,y)) (pairKernel ω (y,y))
    0 ≤ M ∧ ‖a • action (pairKernel ω) v x+b • action (pairKernel ω) v y‖^2 ≤
      M * formValue volume (pairKernel ω) v := by
  obtain ⟨hi,hi'⟩ := action_as_pulse hω hv x
  obtain ⟨hj,hj'⟩ := action_as_pulse hω hv y
  obtain ⟨hk,hk'⟩ := pulse_norm hω hv
  have h := column_bound a b (atom_meas ω x) (atom_meas ω y) (pulse_meas ω hv.meas)
    (atom_product hω x x).1 (atom_product hω x y).1 (atom_product hω y y).1 hi hj hk
  rw [(atom_product hω x x).2,(atom_product hω x y).2,(atom_product hω y y).2,
    ← hi',← hj',hk'] at h
  exact h

theorem direct_evaluation (hω : 0 < ω) (hv : PairSlice ω v) (a b : ℝ) (x y : Momentum) :
    let M := twoGram a b (columnKernel ω x x) (columnKernel ω x y) (columnKernel ω y y)
    0 ≤ M ∧ ‖a • action (pairKernel ω) v x+b • action (pairKernel ω) v y‖^2 ≤
      M * ∫ z, ‖v z‖^2 := by
  have hm (x : Momentum) : Measurable (fun t => pairKernel ω (x,t)) := by
    unfold pairKernel; fun_prop
  have h := column_bound a b (hm x) (hm y) hv.meas
    (pair_column_integral hω x x).1 (pair_column_integral hω x y).1 (pair_column_integral hω y y).1
    (pair_action_integrable hω hv x) (pair_action_integrable hω hv y) (pair_slicenorm hω hv)
  rw [(pair_column_integral hω x x).2,(pair_column_integral hω x y).2,
    (pair_column_integral hω y y).2] at h
  exact h

end
end Stability
