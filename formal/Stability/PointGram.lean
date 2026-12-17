import Stability.ActionThreshold

/-! The pair action as an evaluation of the Laplace transform of a charge.
The chosen time scale puts both factors of pi into the exponential. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def atom (ω : ℝ) (x : Momentum) := heat (2*π^2*(‖x‖^2+ω^2))
def pulse (ω : ℝ) (u : Momentum → ℂ) (t : ℝ) := ∫ x, atom ω x t • u x

variable {ω : ℝ} {u : Momentum → ℂ}

lemma atom_meas (ω : ℝ) (x : Momentum) : Measurable (atom ω x) := by
  unfold atom heat; fun_prop

lemma pulse_meas (ω : ℝ) (hu : Measurable u) : Measurable (pulse ω u) := by
  have hm : Measurable (fun p : ℝ × Momentum => atom ω p.2 p.1 • u p.2) := by
    unfold atom heat; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma atom_product (hω : 0 < ω) (x y : Momentum) :
    Integrable (fun t => atom ω x t * atom ω y t) timeMeasure ∧
    (∫ t, atom ω x t * atom ω y t ∂timeMeasure) = pairKernel ω (x,y) := by
  have he : (fun t => atom ω x t * atom ω y t) =
      heat (2*π^2*(‖x‖^2+‖y‖^2+2*ω^2)) := by
    funext t
    rw [atom,atom,heat,heat,heat,← exp_add]
    congr 1
    ring
  rw [he]
  exact heat_laplace (by positivity)

lemma atom_integrand {ω : ℝ} (hω : 0 < ω) (x y : Momentum) (z : ℂ) :
    Integrable (fun t => atom ω x t • atom ω y t • z) timeMeasure ∧
    (∫ t, atom ω x t • atom ω y t • z ∂timeMeasure) = pairKernel ω (x,y) • z ∧
    (∫ t, ‖atom ω x t • atom ω y t • z‖ ∂timeMeasure) = ‖pairKernel ω (x,y) • z‖ := by
  obtain ⟨hi,hv⟩ := atom_product hω x y
  simp_rw [smul_smul]
  refine ⟨hi.smul_const _,?_,?_⟩
  · rw [integral_smul_const,hv]
  have hn (t : ℝ) : 0 ≤ atom ω x t * atom ω y t := mul_nonneg (exp_pos _).le (exp_pos _).le
  simp only [norm_smul,Real.norm_of_nonneg (hn _),integral_mul_const,hv,
    Real.norm_of_nonneg (pair_kernel_nonneg _ _)]

theorem action_as_pulse (hω : 0 < ω) (hu : PairSlice ω u) (x : Momentum) :
    Integrable (fun t => atom ω x t • pulse ω u t) timeMeasure ∧
    action (pairKernel ω) u x = ∫ t, atom ω x t • pulse ω u t ∂timeMeasure := by
  let F := fun y t => atom ω x t • atom ω y t • u y
  have hm : Measurable (Function.uncurry F) := by
    have := hu.meas
    unfold Function.uncurry F atom heat; fun_prop
  have hi : Integrable (Function.uncurry F) (volume.prod timeMeasure) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (atom_integrand hω x y (u y)).1),?_⟩
    apply (pair_action_integrable hω hu x).norm.congr
    exact Eventually.of_forall fun y => (atom_integrand hω x y (u y)).2.2.symm
  have he : action (pairKernel ω) u x = ∫ y, ∫ t, F y t ∂timeMeasure := by
    exact integral_congr_ae (Eventually.of_forall fun y => (atom_integrand hω x y (u y)).2.1.symm)
  have hj : Integrable (fun t => ∫ y, F y t) timeMeasure := hi.integral_prod_right
  rw [he,integral_integral_swap hi]
  simp only [F,integral_smul,pulse,and_true] at hj ⊢
  exact hj

theorem pulse_norm (hω : 0 < ω) (hu : PairSlice ω u) :
    Integrable (fun t => ‖pulse ω u t‖^2) timeMeasure ∧
    (∫ t, ‖pulse ω u t‖^2 ∂timeMeasure) = formValue volume (pairKernel ω) u := by
  let T := fun (t : ℝ) (p : Pair3) => atom ω p.1 t * atom ω p.2 t
  have hm : Measurable (Function.uncurry T) := by
    unfold T Function.uncurry atom heat; fun_prop
  have he (t : ℝ) : formValue volume (T t) u = ‖pulse ω u t‖^2 := by
    simp only [T,pulse,Complex.real_smul]
    exact form_rank_one (μ:=volume) (fun x => atom ω x t) u
  have hn : ∀ᵐ t ∂timeMeasure, ∀ p, 0 ≤ T t p :=
    Eventually.of_forall fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le
  have hr : ∀ᵐ p ∂volume.prod volume, Integrable (fun t => T t p) timeMeasure ∧
      (∫ t, T t p ∂timeMeasure) = pairKernel ω p :=
    Eventually.of_forall fun p => atom_product hω p.1 p.2
  have hv := form_mixture hm hr hn hu.meas (pair_absolute hu)
  simp_rw [he] at hv
  refine ⟨?_,hv.symm⟩
  let F := fun p t => kernelForm (T t) u p
  have hf : Measurable (Function.uncurry F) := by
    have := hu.meas
    unfold Function.uncurry F kernelForm T atom heat
    fun_prop
  have hh := hr.mono (fun p hp => kernel_form_row hp (hn.mono fun _ h => h p) u)
  have hF : Integrable (Function.uncurry F) ((volume.prod volume).prod timeMeasure) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    exact ⟨hh.mono fun _ h => h.1,(pair_absolute hu).norm.congr (hh.mono fun _ h => h.2.2.symm)⟩
  apply hF.integral_prod_right.re.congr
  exact Eventually.of_forall he

end
end Stability
