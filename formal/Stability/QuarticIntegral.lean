import Stability.GridInput

/-! Integrate the nonnegative polynomial majorant on the reference
square. The factor 45 clears denominators of every mixed moment. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def lineFour (a b c d e t : ℝ) := a+b*t+c*t^2+d*t^3+e*t^4

lemma integral_four (a b c d e : ℝ) :
    (∫ t in Ioo (-1:ℝ) 1, lineFour a b c d e t) = 2*(a+c/3+e/5) := by
  let F := fun t : ℝ => a*t+b*t^2/2+c*t^3/3+d*t^4/4+e*t^5/5
  have hd (t : ℝ) : HasDerivAt F (lineFour a b c d e t) t := by
    convert ((((((hasDerivAt_id' t).const_mul a).add
      (((hasDerivAt_pow 2 t).const_mul b).div_const 2)).add
      (((hasDerivAt_pow 3 t).const_mul c).div_const 3)).add
      (((hasDerivAt_pow 4 t).const_mul d).div_const 4)).add
      (((hasDerivAt_pow 5 t).const_mul e).div_const 5)) using 1
    norm_num [lineFour]
    ring
  have hc : Continuous (lineFour a b c d e) := by unfold lineFour; fun_prop
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  unfold F
  ring

def jetTop (v : Jet) (x y : ℝ) := evalQuartic x y v.p + (jetBuffer v:ℝ)
def jetMid (v : Jet) (x : ℝ) :=
  2*((v.p.a00:ℝ)+jetBuffer v+v.p.a10*x+v.p.a20*x^2+v.p.a30*x^3+v.p.a40*x^4+
    ((v.p.a02:ℝ)+v.p.a12*x+v.p.a22*x^2)/3+v.p.a04/5)

lemma jet_top_nonneg (v : Jet) {x y : ℝ} (p : LocalPoint x y) : 0 ≤ jetTop v x y := by
  have hs : quarticRest v.p - v.p.a00 ≤ jetBuffer v := le_max_right _ _
  have hv : (quarticRest v.p:ℝ) - v.p.a00 ≤ jetBuffer v := by exact_mod_cast hs
  rw [jetTop,evalQuartic]
  linarith only [hv,(abs_le.mp (eval_rest_bound p v.p)).1]

lemma jet_top_upper {x y a : ℝ} {v : Jet} (ha : Covers x y v a) (ho : v.ok = true) :
    a ≤ jetTop v x y / jetScale := by
  have h : (v.err:ℝ) ≤ jetBuffer v := by exact_mod_cast (show v.err ≤ jetBuffer v from le_max_left _ _)
  rw [le_div_iff₀ jet_scale_real,jetTop]
  linarith only [h,(abs_le.mp (ha ho)).2]

lemma jet_top_integral (v : Jet) (x : ℝ) :
    (∫ y in Ioo (-1:ℝ) 1, jetTop v x y) = jetMid v x := by
  have he : jetTop v x = lineFour
      ((v.p.a00:ℝ)+jetBuffer v+v.p.a10*x+v.p.a20*x^2+v.p.a30*x^3+v.p.a40*x^4)
      ((v.p.a01:ℝ)+v.p.a11*x+v.p.a21*x^2+v.p.a31*x^3)
      ((v.p.a02:ℝ)+v.p.a12*x+v.p.a22*x^2)
      ((v.p.a03:ℝ)+v.p.a13*x) v.p.a04 := by
    ext y
    simp only [jetTop,evalQuartic,evalRest,evalD1,evalD2,evalD3,evalD4,lineFour]
    ring
  rw [he,integral_four]
  rfl

lemma jet_mid_integral (v : Jet) :
    (∫ x in Ioo (-1:ℝ) 1, jetMid v x) = 4*(jetMean45 v:ℝ)/45 := by
  have he : jetMid v = lineFour
      (2*((v.p.a00:ℝ)+jetBuffer v+v.p.a02/3+v.p.a04/5))
      (2*((v.p.a10:ℝ)+v.p.a12/3)) (2*((v.p.a20:ℝ)+v.p.a22/3))
      (2*v.p.a30) (2*v.p.a40) := by
    ext x; unfold jetMid lineFour; ring
  rw [he,integral_four,jetMean45]
  push_cast
  ring

lemma in_standard {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) : |x| ≤ 1 := (abs_lt.mpr h).le

lemma jet_mid_nonneg (v : Jet) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 ≤ jetMid v x := by
  rw [← jet_top_integral]
  exact setIntegral_nonneg measurableSet_Ioo fun y hy =>
    jet_top_nonneg v ⟨in_standard hx,in_standard hy⟩

lemma jet_mean_nonneg (v : Jet) : 0 ≤ jetMean45 v := by
  have hi : 0 ≤ ∫ x in Ioo (-1:ℝ) 1, jetMid v x :=
    setIntegral_nonneg measurableSet_Ioo fun _ hx => jet_mid_nonneg v hx
  rw [jet_mid_integral] at hi
  exact_mod_cast (by linarith : 0 ≤ (jetMean45 v:ℝ))

end
end Stability
