import Stability.FeynmanIdentity
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Integration in a Cartesian frame for the light Feynman integral.
We use the product model of Euclidean three-space with Lebesgue measure,
in which the first axis is the direction of the projection. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 1000000

abbrev Plane := ℝ × ℝ
abbrev Space3 := ℝ × Plane
def square2 (z : Plane) := z.1^2+z.2^2
def square3 (z : Space3) := z.1^2+square2 z.2

lemma square2_nonneg (z : Plane) : 0 ≤ square2 z := by unfold square2; positivity
lemma square3_nonneg (z : Space3) : 0 ≤ square3 z := by unfold square3 square2; positivity

lemma square3_pos {z : Space3} (hz : z ≠ 0) : 0 < square3 z := by
  rcases z with ⟨a,b,c⟩
  simp only [square3,square2]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by intro h; exact hz (by rw [ha,hb,h]; rfl)
      positivity
    positivity
  positivity

lemma positive_integral_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hn
  exact h.ne' (integral_undef hn)

lemma prod_nonneg_integrable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α → β → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hn : ∀ᵐ x ∂μ, ∀ y, 0 ≤ f x y)
    (hi : ∀ᵐ x ∂μ, Integrable (f x) ν)
    (hg : Integrable (fun x => ∫ y, f x y ∂ν) μ) :
    Integrable (Function.uncurry f) (μ.prod ν) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨hi,hg.congr ?_⟩
  filter_upwards [hn] with x hx
  simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (hx _)]

lemma plane_polar {d : ℝ} (hd : 0 < d) :
    (∫ z : Plane, 1/(square2 z + d)^3) = π/(2*d^2) := by
  let f := fun z : Plane => 1/(square2 z + d)^3
  let g := fun r : ℝ => r/(r^2+d)^3
  have he : (fun p : Plane => p.1 • f (polarCoord.symm p)) = fun p => g p.1 * 1 := by
    ext p
    simp only [f,g,polarCoord_symm_apply,square2,smul_eq_mul]
    rw [show (p.1*cos p.2)^2+(p.1*sin p.2)^2 = p.1^2 by
      rw [mul_pow,mul_pow,← mul_add, Real.cos_sq_add_sin_sq,mul_one]]
    ring
  change (∫ z, f z) = _
  rw [← integral_comp_polarCoord_symm f, he, polarCoord_target, Measure.volume_eq_prod,
      setIntegral_prod_mul g (fun _ => (1:ℝ)),setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith [pi_pos] : -π ≤ π),smul_eq_mul]
  have hv : (∫ r in Ioi (0:ℝ), 2*π*g r) = π/(2*d^2) := by
    simp only [g, ← mul_div_assoc]
    exact transverse_integral hd
  rw [integral_const_mul] at hv
  linarith

def linearCube (c d : ℝ) (z : Space3) := |z.1+c|/(square3 z+d)^3
def linearLine (c d v : ℝ) := (π/2)*(|v+c|/(v^2+d)^2)

lemma linear_cube_slice {d : ℝ} (hd : 0 < d) (c v : ℝ) :
    Integrable (fun w : Plane => linearCube c d (v,w)) ∧
    (∫ w : Plane, linearCube c d (v,w)) = linearLine c d v := by
  have hp : 0 < v^2+d := by positivity
  have hi : Integrable (fun w : Plane => 1/(square2 w+(v^2+d))^3) :=
    positive_integral_integrable (by rw [plane_polar hp]; positivity)
  have he : (fun w : Plane => linearCube c d (v,w)) =
      fun w => |v+c| *(1/(square2 w+(v^2+d))^3) := by
    ext w
    dsimp [linearCube,square3]
    ring
  rw [he,integral_const_mul,plane_polar hp]
  refine ⟨hi.const_mul _,?_⟩
  unfold linearLine
  field_simp

lemma linear_line_integral {d : ℝ} (hd : 0 < d) (c : ℝ) :
    (∫ v, linearLine c d v) = (π/2)*((1+(c/√d)*arctan (c/√d))/d) := by
  unfold linearLine
  rw [integral_const_mul,longitudinal_integral hd c]

lemma linear_line_positive (y : ℝ) : 0 < 1+y*arctan y := by
  rcases le_total 0 y with h|h
  · have := Real.arctan_nonneg.mpr h; positivity
  have hp := Real.arctan_nonneg.mpr (neg_nonneg.mpr h)
  rw [arctan_neg] at hp
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg_of_nonpos_of_nonpos h (by linarith))

lemma linear_cube_integral {d : ℝ} (hd : 0 < d) (c : ℝ) :
    (∫ z, linearCube c d z) = (π/2)*((1+(c/√d)*arctan (c/√d))/d) := by
  have hi : Integrable (linearLine c d) := by
    apply positive_integral_integrable
    rw [linear_line_integral hd]
    have := linear_line_positive (c/√d)
    positivity
  have h : Integrable (linearCube c d) := by
    rw [Measure.volume_eq_prod]
    apply prod_nonneg_integrable (f := fun v w => linearCube c d (v,w))
    · unfold Function.uncurry linearCube square3 square2; fun_prop
    · exact Eventually.of_forall fun v w => by unfold linearCube square3 square2; positivity
    · exact Eventually.of_forall fun v => (linear_cube_slice hd c v).1
    · simp_rw [fun v => (linear_cube_slice hd c v).2]
      exact hi
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h]
  simp_rw [fun v => (linear_cube_slice hd c v).2]
  exact linear_line_integral hd c

end
end Stability

