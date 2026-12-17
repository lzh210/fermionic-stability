import Stability.QuarticIntegral
import Stability.GridProof

/-! Change of variables for a single cell. Every bound is on the
integral of the positive part. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 710000

def rectArea (f : Plane → ℝ) (a b c d : ℝ) :=
  ∫⁻ s in Ioo a b, ∫⁻ u in Ioo c d, ENNReal.ofReal (f (s,u))

def gridArea (f : Plane → ℝ) (q : RectBox) :=
  rectArea f (gridReal q.a) (gridReal q.b) (gridReal q.c) (gridReal q.d)

def scoreReal (k : ℤ) : ℝ := (k:ℝ)/(45*jetScale*gridScale^2)
def unitLine := Ioo (-1:ℝ) 1

variable {a b c d x : ℝ}

lemma to_cell_range (h : a < b) (hx : x ∈ unitLine) :
    toCell a b x ∈ Ioo a b := by
  have h₁ := hx.1
  have h₂ := hx.2
  unfold toCell
  constructor <;> nlinarith

lemma to_cell_image (h : a < b) : toCell a b '' unitLine = Ioo a b := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact to_cell_range h hx
  rintro ⟨ha,hb⟩
  have hd := sub_pos.mpr h
  refine ⟨(2*y-a-b)/(b-a),⟨(lt_div_iff₀ hd).mpr ?_,(div_lt_iff₀ hd).mpr ?_⟩,?_⟩
  · linarith
  · linarith
  unfold toCell
  field_simp
  ring

lemma to_cell_lintegral (h : a < b) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo a b, f s) =
      ENNReal.ofReal ((b-a)/2) * ∫⁻ x in unitLine, f (toCell a b x) := by
  have hd : ∀ x ∈ unitLine, HasDerivWithinAt (toCell a b) ((b-a)/2) unitLine x := by
    intro x _
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul ((b-a)/2)).const_add
      ((a+b)/2)).hasDerivWithinAt (s:=unitLine)
  have hi : InjOn (toCell a b) unitLine := by
    intro x _ y _ he
    exact mul_left_cancel₀ (div_pos (sub_pos.mpr h) (by norm_num)).ne' (add_left_cancel he)
  rw [← to_cell_image h,lintegral_image_eq_lintegral_abs_deriv_mul (show MeasurableSet unitLine from measurableSet_Ioo) hd hi,
    abs_of_pos (div_pos (sub_pos.mpr h) (by norm_num : (0:ℝ)<2)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma rect_area_cell (h : a < b) (h' : c < d) (f : Plane → ℝ) :
    rectArea f a b c d = ENNReal.ofReal ((b-a)/2) * (ENNReal.ofReal ((d-c)/2) *
      ∫⁻ x in unitLine, ∫⁻ y in unitLine, ENNReal.ofReal (f (toCell a b x,toCell c d y))) := by
  rw [rectArea,to_cell_lintegral h]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => to_cell_lintegral h' (fun y => ENNReal.ofReal (f (toCell a b x,y)))

lemma unit_nonnegative {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x ∈ unitLine, 0 ≤ f x) :
    (∫⁻ x in unitLine, ENNReal.ofReal (f x / jetScale)) =
    ENNReal.ofReal ((∫ x in unitLine, f x)/jetScale) := by
  have hi : IntegrableOn f unitLine :=
    (hc.continuousOn.integrableOn_Icc (a:=-1) (b:=1)).mono_set Ioo_subset_Icc_self
  rw [← integral_div,ofReal_integral_eq_lintegral_ofReal (hi.div_const _)]
  filter_upwards [ae_restrict_mem (show MeasurableSet unitLine from measurableSet_Ioo)] with x hx
  exact div_nonneg (hn x hx) jet_scale_real.le

theorem jet_area (v : Jet) :
    (∫⁻ x in unitLine, ∫⁻ y in unitLine, ENNReal.ofReal (jetTop v x y/jetScale)) =
    ENNReal.ofReal ((4*(jetMean45 v:ℝ)/45)/jetScale) := by
  have he : ∀ x ∈ unitLine, (∫⁻ y in unitLine, ENNReal.ofReal (jetTop v x y/jetScale)) =
      ENNReal.ofReal (jetMid v x/jetScale) := by
    intro x hx
    rw [unit_nonnegative (f:=jetTop v x),unitLine,jet_top_integral]
    · unfold jetTop evalQuartic evalRest evalD1 evalD2 evalD3 evalD4; fun_prop
    intro y hy
    exact jet_top_nonneg v ⟨in_standard hx,in_standard hy⟩
  rw [setLIntegral_congr_fun (show MeasurableSet unitLine from measurableSet_Ioo)
    (g:=fun x => ENNReal.ofReal (jetMid v x/jetScale)) he,
    unit_nonnegative (f:=jetMid v) (by unfold jetMid; fun_prop) (fun x hx => jet_mid_nonneg v hx),
    unitLine,jet_mid_integral]

end
end Stability
