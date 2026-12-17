import Stability.MirrorSchur

/-! Orthogonal parity splitting on measurable charges. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

abbrev Isometry3 := Momentum ≃ₗᵢ[ℝ] Momentum
abbrev Vector3 := Momentum → ℂ
def evenPart (R : Isometry3) (u : Vector3) (x : Momentum) :=
  (1/2:ℝ) • (u x + u (R x))
def oddPart (R : Isometry3) (u : Vector3) (x : Momentum) :=
  (1/2:ℝ) • (u x - u (R x))

lemma even_domain {u : Vector3} (hu : SingleDomain u) (R : Isometry3) :
    SingleDomain (evenPart R u) :=
  single_domain_mul (single_domain_add hu (single_domain_rotate hu R)) _

lemma odd_domain {u : Vector3} (hu : SingleDomain u) (R : Isometry3) :
    SingleDomain (oddPart R u) := by
  have h := single_domain_mul (single_domain_add hu
    (single_domain_mul (single_domain_rotate hu R) (-1))) (1/2)
  simpa only [oddPart,Function.comp_apply,neg_smul,one_smul,sub_eq_add_neg] using h

lemma even_fixed {R : Isometry3} (hR : Function.Involutive R) (u : Vector3) (x : Momentum) :
    evenPart R u (R x) = evenPart R u x := by
  rw [evenPart,hR,evenPart,add_comm]

lemma odd_reversed {R : Isometry3} (hR : Function.Involutive R) (u : Vector3) (x : Momentum) :
    oddPart R u (R x) = -oddPart R u x := by
  rw [oddPart,hR,oddPart,← smul_neg,neg_sub]

lemma even_commute {R S : Isometry3} (h : Function.Commute R S)
    {u : Vector3} (hu : ∀ x, u (R x) = u x) (x : Momentum) :
    evenPart S u (R x) = evenPart S u x := by
  rw [evenPart,← h x,hu,hu,evenPart]

lemma even_preserves_odd {u : Vector3} (hu : ∀ x, u (-x) = -u x) (S : Isometry3)
    (x : Momentum) : evenPart S u (-x) = -evenPart S u x := by
  rw [evenPart,map_neg,hu,hu,evenPart,← smul_neg,neg_add]

lemma split_form_density (R : Isometry3) (u : Vector3) (K : Pair3 → ℝ)
    (p : Pair3) : kernelForm K (evenPart R u) p + kernelForm K (oddPart R u) p =
      (kernelForm K u p + kernelForm K (u ∘ R) p)/2 := by
  simp only [kernelForm,evenPart,oddPart,Complex.real_smul,map_mul,map_add,map_sub,
    map_div₀,map_one,map_ofNat,Function.comp_apply,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

def singleValue (c m : ℝ) (u : Vector3) := formValue volume (singleKernel c m) u

lemma single_value_rotate (R : Isometry3) (c m : ℝ) (u : Vector3) :
    singleValue c m (u ∘ R) = singleValue c m u := by
  have hm := R.toHomeomorph.measurableEmbedding
  have hp := R.measurePreserving.prod R.measurePreserving
  unfold singleValue formValue
  rw [← hp.integral_comp (hm.prodMap hm) (kernelForm (singleKernel c m) u)]
  simp only [kernelForm,Prod.map,Function.comp_apply,single_diag_symmetry]

theorem single_value_split {c m : ℝ} (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    {u : Vector3} (hu : SingleDomain u) (R : Isometry3) :
    singleValue c m u = singleValue c m (evenPart R u) + singleValue c m (oddPart R u) := by
  have h := single_value_rotate R c m u
  unfold singleValue formValue at *
  conv_rhs =>
    rw [← Complex.add_re,← integral_add (single_abs_bound hc hc' hm (even_domain hu R)).1
      (single_abs_bound hc hc' hm (odd_domain hu R)).1]
  simp_rw [split_form_density]
  rw [integral_div,integral_add (single_abs_bound hc hc' hm hu).1
    (single_abs_bound hc hc' hm (single_domain_rotate hu R)).1]
  rw [div_eq_mul_inv,Complex.mul_re,Complex.add_re,h]
  norm_num
  ring

structure RadialCost (r : Momentum → ℝ) : Prop where
  rotate : ∀ (R : Isometry3) x, r (R x) = r x
  finite : ∀ {u : Vector3}, SingleDomain u → Integrable (fun x => r x*‖u x‖^2)

def singleCost (r : Momentum → ℝ) (u : Vector3) := ∫ x, r x*‖u x‖^2

lemma split_price (R : Isometry3) (u : Vector3) (r : Momentum → ℝ)
    (x : Momentum) :
    r x*‖evenPart R u x‖^2 + r x*‖oddPart R u x‖^2 =
      (r x*‖u x‖^2+r x*‖(u ∘ R) x‖^2)/2 := by
  simp only [evenPart,oddPart,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    Function.comp_apply]
  linear_combination (r x/4)*parallelogram_law_with_norm ℝ (u x) (u (R x))

lemma single_cost_split {r : Momentum → ℝ} (hr : RadialCost r)
    {u : Vector3} (hu : SingleDomain u) (R : Isometry3) :
    singleCost r u = singleCost r (evenPart R u) + singleCost r (oddPart R u) := by
  have h := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun x => r x*‖u x‖^2)
  simp only [hr.rotate] at h
  unfold singleCost
  rw [← integral_add (hr.finite (even_domain hu R)) (hr.finite (odd_domain hu R))]
  simp_rw [split_price]
  rw [integral_div,integral_add (hr.finite hu) (hr.finite (single_domain_rotate hu R))]
  simp only [Function.comp_apply,h]
  ring

end
end Stability
