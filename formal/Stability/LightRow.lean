import Stability.LightScale
import Stability.LightParameters

/-! The absolute row inequality for the unnormalized exchange, at each
fixed heavy spectator p and every value of the light momentum k. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 1200000

def lightDiag (b m : ℝ) (y : Momentum) := √((1-b^2)*‖y‖^2+m)
def oddWeighted (b m : ℝ) (y h z : Momentum) :=
  |lightOdd b m y z| * invSquare (z-h)

lemma odd_weight_nonneg (b m : ℝ) (y h z : Momentum) : 0 ≤ oddWeighted b m y h z := by
  unfold oddWeighted invSquare; positivity

lemma odd_weight_measurable (b m : ℝ) (y h : Momentum) :
    Measurable (oddWeighted b m y h) := by
  have hi : Measurable (fun z : Momentum => ⟪y,z⟫) := (continuous_const.inner continuous_id).measurable
  unfold oddWeighted lightOdd invSquare
  fun_prop

lemma translated_row {b m : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000))
    (y h : Momentum) (hh : 30*‖h‖^2 ≤ m) :
    Integrable (oddWeighted b m y h) ∧
    (∫ z, oddWeighted b m y h z) ≤ lightLimit b / lightDiag b m y := by
  have hm : 0 ≤ m := le_trans (by positivity) hh
  have h₀ := hb.1
  have h₁ := (light_parameters hb).1
  have hκ : 0 < 1-b^2 := by nlinarith
  have hlim : 0 < lightLimit b := by
    unfold lightLimit
    have := (light_parameters hb).2.2.1
    linarith
  by_cases hy : y = 0
  · have he : oddWeighted b m y h = fun _ => 0 := by
      ext z; simp [hy,oddWeighted,lightOdd]
    rw [he]
    exact ⟨integrable_zero _ _ _,by rw [integral_zero]; unfold lightDiag; positivity⟩
  have hpos := norm_pos_iff.mpr hy
  let B := ‖y‖^2+m
  let R := √B
  have hp : 0 < B := by unfold B; positivity
  have hr : 0 < R := by unfold R; positivity
  have he : R^2=B := Real.sq_sqrt hp.le
  have hv := light_scale_bound hr (y:=y) (h:=h) (by rw [he]; exact add_le_add_left hh _)
  rw [he] at hv
  let C := b/(π^2*(1-b^2))
  have hc : 0 < C := by unfold C; positivity
  have hg : 0 < lightDiag b m y := by unfold lightDiag; positivity
  have hg' : lightDiag b m y ≤ R := by
    apply sqrt_le_sqrt
    unfold B
    nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg ‖y‖)]
  have hmajor (z : Momentum) : oddWeighted b m y h z ≤ C*lightConvolution B y h z :=
    light_odd_dominate h₀ h₁ hm hp h z
  have hi : Integrable (oddWeighted b m y h) := by
    apply (hv.1.const_mul C).mono' (odd_weight_measurable _ _ _ _).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (odd_weight_nonneg _ _ _ _ _)]
    exact hmajor z
  refine ⟨hi,?_⟩
  apply (integral_mono hi (hv.1.const_mul C) hmajor).trans
  rw [integral_const_mul]
  apply le_trans _ (div_le_div_of_nonneg_left hlim.le hg hg')
  rw [le_div_iff₀ hr,mul_assoc,mul_comm _ R]
  exact (mul_le_mul_of_nonneg_left hv.2 hc.le).trans (light_parameters hb).2.2.2

def lightShift (b : ℝ) (p : Momentum) := (b/(1+b)) • p
def lightOffset (b : ℝ) (p : Momentum) := 2*(b/(1+b))*‖p‖^2
def lightSigned (b : ℝ) (p k k' : Momentum) :=
  lightOdd b (lightOffset b p) (k+lightShift b p) (k'+lightShift b p)
def lightEnergy (b : ℝ) (p k : Momentum) :=
  lightDiag b (lightOffset b p) (k+lightShift b p)

lemma shift_offset_bound {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000)) (p : Momentum) :
    30*‖lightShift b p‖^2 ≤ lightOffset b p := by
  have h₀ := hb.1
  have hp : 0 ≤ b/(1+b) := by positivity
  rw [lightShift,lightOffset,norm_smul,Real.norm_of_nonneg hp,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [(light_parameters hb).2.1]

theorem light_row {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (137/2000)) (p k : Momentum) :
    Integrable (fun k' => |lightSigned b p k k'| * invSquare k') ∧
    (∫ k', |lightSigned b p k k'| * invSquare k') ≤ lightLimit b / lightEnergy b p k := by
  let h := lightShift b p
  let H := oddWeighted b (lightOffset b p) (k+h) h
  have hv := translated_row hb (k+h) h (shift_offset_bound hb p)
  have he : (fun k' => |lightSigned b p k k'| * invSquare k') = fun k' => H (h+k') := by
    ext k'
    dsimp only [H,lightSigned,oddWeighted,h]
    rw [add_comm _ k',add_sub_cancel_right]
  rw [he,integral_add_left_eq_self]
  exact ⟨hv.1.comp_add_left _,hv.2⟩

end
end Stability

