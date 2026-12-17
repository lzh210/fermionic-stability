import Stability.Mirror
import Stability.TrimerAnnulus

/-! Reduction of every coordinate Schur test to the same directional
row. The radial profile can be varied for the spectral shift. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

structure RowWeight (w : ℝ → ℝ) : Prop where
  meas : Measurable w
  pos : ∀ t, 0 < w t
  bound : ∀ t, w t ≤ 1

def directed (c m : ℝ) (w : ℝ → ℝ) (n x y : Momentum) :=
  singleKernel c m (x,y)*(w ‖y‖*⟪n,y⟫/‖y‖^3)
def dirRow (c m : ℝ) (w : ℝ → ℝ) (x : Momentum) :=
  ‖x‖^2/w ‖x‖ * ∫ y, directed c m w (direction x) x y

variable {c m : ℝ} {w : ℝ → ℝ} {n x : Momentum}

lemma directed_integrable (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hw : RowWeight w)
    (hn : ‖n‖ = 1) (hx : x ≠ 0) : Integrable (directed c m w n x) := by
  apply (single_row_crude hc hc' hm hx).1.mono'
  · have h := hw.meas
    apply Measurable.aestronglyMeasurable
    unfold directed singleKernel singleSquare
    fun_prop
  filter_upwards [momentum_ne_zero] with y hy
  rw [directed,Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hs := abs_real_inner_le_norm n y
  rw [hn,one_mul] at hs
  have hu := (mul_le_mul_of_nonneg_right (hw.bound ‖y‖) (abs_nonneg ⟪n,y⟫)).trans
    ((one_mul _).le.trans hs)
  have hp := norm_pos_iff.mpr hy
  rw [abs_div,abs_mul,abs_of_pos (hw.pos _),abs_of_pos (by positivity : 0 < ‖y‖^3),invSquare]
  field_simp
  exact hu

lemma directed_rotation (R : Momentum ≃ₗᵢ[ℝ] Momentum) (c m : ℝ) (w : ℝ → ℝ)
    (n x : Momentum) :
    (∫ y, directed c m w (R n) (R x) y) = ∫ y, directed c m w n x y := by
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (directed c m w (R n) (R x))]
  simp only [directed,single_diag_symmetry,R.norm_map,R.inner_map_map]

lemma dir_row_rotate (R : Momentum ≃ₗᵢ[ℝ] Momentum) (c m : ℝ) (w : ℝ → ℝ) (x : Momentum) :
    dirRow c m w (R x) = dirRow c m w x := by
  have hd : direction (R x) = R (direction x) := by
    rw [direction,R.norm_map,direction,map_smul]
  rw [dirRow,hd,R.norm_map,directed_rotation,dirRow]

lemma directed_along (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hw : RowWeight w)
    (hn : ‖n‖ = 1) (hx : x ≠ 0) :
    (∫ y, directed c m w n x y) =
      ⟪n,direction x⟫ * ∫ y, directed c m w (direction x) x y := by
  let d := direction x
  have hd : ‖d‖ = 1 := norm_direction hx
  let R := (Submodule.span ℝ ({d} : Set Momentum)).reflection
  have hv : ∀ z, R z = (2*⟪d,z⟫) • d-z := by
    intro z
    unfold R
    rw [Submodule.reflection_singleton_apply,hd,RCLike.ofReal_one,one_pow,div_one,
      two_smul ℕ,mul_smul,two_smul ℝ]
  have hR : R x = x := by
    have hd' : R d = d := Submodule.reflection_mem_subspace_eq_self
      (Submodule.subset_span (mem_singleton d))
    have he : ‖x‖ • d = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
    calc
      _ = R (‖x‖ • d) := by rw [he]
      _ = _ := by rw [map_smul,hd',he]
  have h₁ := directed_integrable hc hc' hm hw hn hx
  have h₂ := directed_integrable hc hc' hm hw ((R.norm_map n).trans hn) hx
  have hi := directed_rotation R c m w n x
  rw [hR] at hi
  have he : (fun y => directed c m w n x y + directed c m w (R n) x y) =
      fun y => (2*⟪n,d⟫) * directed c m w d x y := by
    funext y
    rw [directed,directed,directed,hv,inner_sub_left,real_inner_smul_left,real_inner_comm d n]
    ring
  have hh := congrArg (fun f : Momentum → ℝ => ∫ y, f y) he
  dsimp only at hh
  rw [integral_add h₁ h₂,hi,integral_const_mul] at hh
  change _ = ⟪n,d⟫ * ∫ y, directed c m w d x y
  linarith

end
end Stability
