import Stability.SingleSplit

/-! The directional Schur estimate for the entire odd sector, avoiding
an expansion in spherical harmonics. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

variable {c m : ℝ} {u : Vector3} {n : Momentum}

lemma reflected_odd_value {K : Pair3 → ℝ} (hi : Integrable (kernelForm K u) (volume.prod volume))
    (R : Isometry3) (ho : ∀ x, u (R x) = -u x) :
    formValue volume (reflectedKernel K R) u = formValue volume K u := by
  let S := Prod.map (id : Momentum → Momentum) R
  have hp : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (μ:=volume)).prod R.measurePreserving
  have he : MeasurableEmbedding S :=
    MeasurableEmbedding.id.prodMap R.toHomeomorph.measurableEmbedding
  have hj : Integrable (kernelForm K u ∘ S) (volume.prod volume) := (hp.integrable_comp_emb he).mpr hi
  have hh : kernelForm (reflectedKernel K R) u =
      fun p => (kernelForm K u p + (kernelForm K u ∘ S) p)/2 := by
    funext p
    simp only [kernelForm,reflectedKernel,Function.comp_apply,S,Prod.map,id_eq,ho,
      Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring
  have hv : (∫ p, (kernelForm K u ∘ S) p ∂volume.prod volume) =
      ∫ p, kernelForm K u p ∂volume.prod volume := hp.integral_comp he _
  rw [formValue,hh,integral_div,integral_add hi hj,hv,formValue]
  congr 1
  ring

theorem coordinate_odd_bound (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    {w : ℝ → ℝ} (hw : RowWeight w) (hn : ‖n‖ = 1) {r : Momentum → ℝ}
    (hr : RadialCost r) (hb : ∀ᵐ x, dirRow c m w x ≤ r x) (hu : SingleDomain u)
    (ho : ∀ x, u (mirror n x) = -u x) : singleValue c m u ≤ singleCost r u := by
  have h := mirror_weighted_schur hc hc' hm hw hn hb hu.1 (hr.finite hu)
  rw [singleValue,← reflected_odd_value (single_abs_bound hc hc' hm hu).1 (mirror n) ho]
  exact (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans h.2)

def axisFlip (i : Fin 3) := mirror (EuclideanSpace.single i 1)
lemma axis_flip_apply (i j : Fin 3) (x : Momentum) :
    axisFlip i x j = if i = j then -x j else x j := by
  have hi : ‖(EuclideanSpace.single i 1 : Momentum)‖ = 1 := by simp
  rw [axisFlip,mirror_formula hi,EuclideanSpace.inner_single_left]
  by_cases h : i = j
  · subst j
    simp
    ring
  simp [h,Ne.symm h]

lemma axis_flip_commute (i j : Fin 3) : Function.Commute (axisFlip i) (axisFlip j) := by
  intro x
  ext k
  simp only [axis_flip_apply]
  split_ifs <;> simp

lemma axis_flip_complement (x : Momentum) :
    axisFlip 0 (axisFlip 1 (axisFlip 2 x)) = -x := by
  ext k
  fin_cases k <;> simp [axis_flip_apply]

theorem odd_single_schur (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    {w : ℝ → ℝ} (hw : RowWeight w) {r : Momentum → ℝ}
    (hr : RadialCost r) (hb : ∀ᵐ x, dirRow c m w x ≤ r x) (hu : SingleDomain u)
    (ho : ∀ x, u (-x) = -u x) : singleValue c m u ≤ singleCost r u := by
  have h (i : Fin 3) {v : Vector3} (hv : SingleDomain v)
      (hodd : ∀ x, v (axisFlip i x) = -v x) : singleValue c m v ≤ singleCost r v :=
    coordinate_odd_bound hc hc' hm hw (n:=EuclideanSpace.single i 1) (by simp) hr hb hv hodd
  let v := evenPart (axisFlip 0) u
  let z := evenPart (axisFlip 1) v
  have hv : SingleDomain v := even_domain hu _
  have hz : SingleDomain z := even_domain hv _
  have hz₀ : ∀ x, z (axisFlip 0 x) = z x :=
    even_commute (axis_flip_commute 0 1) (even_fixed (mirror_involution _) u)
  have hz₁ : ∀ x, z (axisFlip 1 x) = z x := even_fixed (mirror_involution _) v
  have hz₂ : ∀ x, z (axisFlip 2 x) = -z x := by
    intro x
    rw [← hz₁,← hz₀,axis_flip_complement]
    exact even_preserves_odd (even_preserves_odd ho _) _ x
  rw [single_value_split hc hc' hm hu (axisFlip 0),single_cost_split hr hu (axisFlip 0)]
  apply add_le_add _ (h 0 (odd_domain hu _) (odd_reversed (mirror_involution _) u))
  rw [single_value_split hc hc' hm hv (axisFlip 1),single_cost_split hr hv (axisFlip 1)]
  exact add_le_add (h 2 hz hz₂) (h 1 (odd_domain hv _) (odd_reversed (mirror_involution _) v))

end
end Stability
