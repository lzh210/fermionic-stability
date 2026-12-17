import Stability.Directional

/-! The exact absolute Schur row of the coordinate-odd kernel. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def mirrorWeight (w : ℝ → ℝ) (n y : Momentum) :=
  w ‖y‖ * |⟪n,y⟫| / ‖y‖^3

variable {c m : ℝ} {w : ℝ → ℝ} {n x : Momentum}

lemma mirror_row_identity (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    (hn : ‖n‖ = 1) (hx : x ≠ 0) (hnx : ⟪n,x⟫ ≠ 0) (y : Momentum) :
    |reflectedKernel (singleKernel c m) (mirror n) (x,y)| * mirrorWeight w n y =
      (⟪n,x⟫/|⟪n,x⟫|/2) * (directed c m w n x y + directed c m w n x (mirror n y)) := by
  have he := absolute_sign_product hnx (mirror_sign hn hc hc' hm hx y)
  unfold directed mirrorWeight
  rw [(mirror n).norm_map,mirror_coordinate hn]
  calc
    _ = (w ‖y‖ / ‖y‖^3) * (|reflectedKernel (singleKernel c m) (mirror n) (x,y)| *
        |⟪n,y⟫|) := by ring
    _ = _ := by rw [he]; simp only [reflectedKernel]; ring

theorem mirror_row (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hw : RowWeight w)
    (hn : ‖n‖ = 1) {x : Momentum} (hx : x ≠ 0) (hnx : ⟪n,x⟫ ≠ 0) :
    Integrable (fun y => |reflectedKernel (singleKernel c m) (mirror n) (x,y)| *
      mirrorWeight w n y) ∧
    (∫ y, |reflectedKernel (singleKernel c m) (mirror n) (x,y)| * mirrorWeight w n y) =
      dirRow c m w x * mirrorWeight w n x := by
  let f := directed c m w n x
  have h₁ : Integrable f := directed_integrable hc hc' hm hw hn hx
  have h₂ : Integrable (fun y => f (mirror n y)) :=
    ((mirror n).measurePreserving.integrable_comp_emb
      (mirror n).toHomeomorph.measurableEmbedding).mpr h₁
  have hv : (∫ y, f (mirror n y)) = ∫ y, f y :=
    (mirror n).measurePreserving.integral_comp (mirror n).toHomeomorph.measurableEmbedding f
  simp_rw [mirror_row_identity hc hc' hm hn hx hnx]
  refine ⟨(h₁.add h₂).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (f:=f) (g:=fun y => f (mirror n y)) h₁ h₂,hv]
  unfold f
  rw [directed_along hc hc' hm hw hn hx,dirRow,mirrorWeight]
  rw [show ⟪n,direction x⟫ = ‖x‖⁻¹*⟪n,x⟫ by rw [direction,real_inner_smul_right]]
  have hp := norm_pos_iff.mpr hx
  have hq := hw.pos ‖x‖
  have ht := abs_pos.mpr hnx
  field_simp
  rw [sq_abs]
  ring

lemma mirror_weight_nonneg (hw : RowWeight w) (n y : Momentum) :
    0 ≤ mirrorWeight w n y := by
  have h := hw.pos ‖y‖
  unfold mirrorWeight
  positivity

lemma mirror_weight_positive (hw : RowWeight w) (hn : ‖n‖ = 1) :
    ∀ᵐ x, 0 < mirrorWeight w n x := by
  filter_upwards [momentum_ne_zero,projection_ne_zero hn] with x hx hd
  have h := hw.pos ‖x‖
  unfold mirrorWeight
  positivity

theorem mirror_weighted_schur (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    (hw : RowWeight w) (hn : ‖n‖ = 1) {r : Momentum → ℝ} (hr : ∀ᵐ x, dirRow c m w x ≤ r x)
    {u : Momentum → ℂ} (hu : Measurable u) (hi : Integrable (fun x => r x*‖u x‖^2)) :
    Integrable (kernelForm (reflectedKernel (singleKernel c m) (mirror n)) u)
      (volume.prod volume) ∧
    (∫ p, ‖kernelForm (reflectedKernel (singleKernel c m) (mirror n)) u p‖ ∂volume.prod volume)
      ≤ ∫ x, r x*‖u x‖^2 := by
  apply weighted_schur _ (single_reflected_symm _ _ _ (mirror_involution n)) _ hu
    (mirror_weight_nonneg hw n) (mirror_weight_positive hw hn) _ hi
  · unfold reflectedKernel singleKernel singleSquare; fun_prop
  · have h := hw.meas
    unfold mirrorWeight; fun_prop
  filter_upwards [momentum_ne_zero,projection_ne_zero hn,hr] with x hx hn' ht
  obtain ⟨hj,hv⟩ := mirror_row hc hc' hm hw hn hx hn'
  exact ⟨hj,hv.le.trans (mul_le_mul_of_nonneg_right ht (mirror_weight_nonneg hw n x))⟩

end
end Stability
