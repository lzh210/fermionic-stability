import Stability.SingleBound

/-! Comparison of the physical single-exchange form with the adverse
odd part, with and without a spectral shift. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 780000

def inversion3 : Isometry3 := LinearIsometryEquiv.neg ℝ
def physicalSingle (c m : ℝ) (p : Pair3) := singleKernel c m (p.1,-p.2)
def oddSingle (c m : ℝ) := reflectedKernel (singleKernel c m) inversion3
def physicalValue (c m : ℝ) (u : Vector3) := formValue volume (physicalSingle c m) u
def oddValue (c m : ℝ) (u : Vector3) := formValue volume (oddSingle c m) u

variable {c m : ℝ} {u : Vector3}

lemma inversion_apply (x : Momentum) : inversion3 x = -x := rfl
lemma inversion_involutive : Function.Involutive inversion3 := fun _ => neg_neg _

lemma single_negative (c m : ℝ) (x y : Momentum) :
    singleKernel c m (x,-y) = singleKernel c m (-x,y) := by
  simp only [singleKernel,singleSquare,norm_neg,inner_neg_left,inner_neg_right]

lemma physical_total (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain u) :
    Integrable (kernelForm (physicalSingle c m) u) (volume.prod volume) ∧
    (∫ p, ‖kernelForm (physicalSingle c m) u p‖ ∂volume.prod volume) ≤
      1/(1-c) * ∫ x, ‖x‖*‖u x‖^2 := by
  have hi : Integrable (fun x => (1/(1-c)*‖x‖)*‖u x‖^2) := by
    simp_rw [mul_assoc]
    exact hu.2.const_mul _
  have hr : ∀ᵐ x : Momentum, Integrable (fun y => |physicalSingle c m (x,y)| * invSquare y) ∧
      (∫ y, |physicalSingle c m (x,y)| * invSquare y) ≤ (1/(1-c)*‖x‖)*invSquare x := by
    filter_upwards [momentum_ne_zero] with x hx
    simpa only [physicalSingle,single_negative c m x,invSquare,norm_neg] using
      single_row_crude hc hc' hm (neg_ne_zero.mpr hx)
  have hs (x y : Momentum) : physicalSingle c m (x,y) = physicalSingle c m (y,x) := by
    simp only [physicalSingle]
    rw [single_negative c m x y,single_kernel_symm]
  have h := weighted_schur (by unfold physicalSingle singleKernel singleSquare; fun_prop)
    hs (by unfold invSquare; fun_prop) hu.1
    (fun _ => by unfold invSquare; positivity)
    (momentum_ne_zero.mono fun _ hx => by unfold invSquare; positivity) hr hi
  simpa only [mul_assoc,integral_const_mul] using h

lemma physical_absolute (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain u) :
    Integrable (kernelForm (physicalSingle c m) u) (volume.prod volume) :=
  (physical_total hc hc' hm hu).1

lemma physical_split_density (c m : ℝ) (u : Vector3) (p : Pair3) :
    kernelForm (singleKernel c m) (evenPart inversion3 u) p -
    kernelForm (singleKernel c m) (oddPart inversion3 u) p =
    (kernelForm (physicalSingle c m) u (p.1,-p.2) +
     kernelForm (physicalSingle c m) u (-p.1,p.2))/2 := by
  simp only [kernelForm,physicalSingle,evenPart,oddPart,inversion_apply,neg_neg,
    single_negative c m (-p.1) p.2,Complex.real_smul,map_mul,map_add,map_sub,map_div₀,
    map_one,map_ofNat,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

lemma physical_mean {f : Pair3 → ℂ} (hi : Integrable f (volume.prod volume)) :
    (∫ p : Pair3, (f (p.1,-p.2)+f (-p.1,p.2))/2 ∂volume.prod volume) =
      ∫ p, f p ∂volume.prod volume := by
  have h := inversion3.toHomeomorph.measurableEmbedding
  have hv₁ := (MeasurePreserving.id (μ:=(volume : Measure Momentum))).prod
    inversion3.measurePreserving
  have hv₂ := inversion3.measurePreserving.prod
    (MeasurePreserving.id (μ:=(volume : Measure Momentum)))
  have h₁ : (∫ p : Pair3, f (p.1,-p.2) ∂volume.prod volume) = ∫ p, f p ∂volume.prod volume :=
    hv₁.integral_comp (MeasurableEmbedding.id.prodMap h) f
  have h₂ : (∫ p : Pair3, f (-p.1,p.2) ∂volume.prod volume) = ∫ p, f p ∂volume.prod volume :=
    hv₂.integral_comp (h.prodMap MeasurableEmbedding.id) f
  have h₃ : Integrable (fun p : Pair3 => f (p.1,-p.2)) (volume.prod volume) :=
    hv₁.integrable_comp_of_integrable hi
  have h₄ : Integrable (fun p : Pair3 => f (-p.1,p.2)) (volume.prod volume) :=
    hv₂.integrable_comp_of_integrable hi
  rw [integral_div,integral_add h₃ h₄,h₁,h₂]
  ring

theorem physical_parity (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain u) :
    physicalValue c m u =
      singleValue c m (evenPart inversion3 u) - singleValue c m (oddPart inversion3 u) := by
  unfold singleValue formValue
  rw [← Complex.sub_re,← integral_sub (single_abs_bound hc hc' hm (even_domain hu inversion3)).1
    (single_abs_bound hc hc' hm (odd_domain hu inversion3)).1]
  simp_rw [physical_split_density]
  rw [physical_mean (physical_absolute hc hc' hm hu)]
  rfl

lemma odd_value_identity (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain u) :
    oddValue c m u = singleValue c m (oddPart inversion3 u) := by
  have he : oddSingle c m = fun p => (1/2)*(singleKernel c m p-physicalSingle c m p) := by
    funext p
    rw [oddSingle,reflectedKernel,physicalSingle,inversion_apply]
    ring
  rw [oddValue,he,form_mul,form_sub (single_abs_bound hc hc' hm hu).1
    (physical_absolute hc hc' hm hu)]
  change 1/2*(singleValue c m u - physicalValue c m u) = _
  rw [single_value_split hc hc' hm hu inversion3,physical_parity hc hc' hm hu]
  ring

theorem odd_value_order (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain u)
    {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ oddValue c (m+s) u ∧ oddValue c (m+s) u ≤ oddValue c m u ∧
    -oddValue c (m+s) u ≤ physicalValue c (m+s) u := by
  have h := add_nonneg hm hs
  have hv := odd_domain hu inversion3
  have hz := even_domain hu inversion3
  rw [odd_value_identity hc hc' h hu,odd_value_identity hc hc' hm hu,physical_parity hc hc' h hu]
  have h₁ := single_gram hc hc' h _ hv.1
  have h₂ := single_gram hc hc' h _ hz.1
  have hd := single_gram_order hc hc' hm hs _ hv.1
  rw [form_sub (single_abs_bound hc hc' hm hv).1 (single_abs_bound hc hc' h hv).1] at hd
  unfold singleValue
  exact ⟨h₁,sub_nonneg.mp hd,by linarith only [h₂]⟩

end
end Stability
