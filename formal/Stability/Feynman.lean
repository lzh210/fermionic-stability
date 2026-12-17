import Stability.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The light Feynman integral. The origin is integrated using the
improper integral of t^(-3/4). Its bound costs at most 1 + 1/125. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section

lemma atan_sqrt {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ √x := by
  have he := Real.sq_sqrt hx
  have hs := Real.sqrt_nonneg x
  by_cases h : x ≤ 1
  · exact (atan_small hx).trans (by nlinarith)
  have hp : 1 ≤ √x := by nlinarith
  let f := fun t : ℝ => t - arctan (t^2)
  have hd (t : ℝ) : HasDerivAt f ((1+t^4-2*t)/(1+t^4)) t := by
    have hh := hasDerivAt_id' t
    have hh' := hh.sub ((hasDerivAt_arctan (t^2)).comp t (hh.pow 2))
    unfold f
    convert hh' using 1
    norm_num
    field_simp
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (f' := fun t => (1+t^4-2*t)/(1+t^4))
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).hasDerivWithinAt
    intro t ht
    have ht' : 1 ≤ t := interior_subset ht
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (t-1),pow_le_pow_right₀ ht' (show 2 ≤ 4 by decide)]
  have hn : 0 ≤ f 1 := by simpa [f] using atan_small (show (0:ℝ) ≤ 1 by norm_num)
  simpa [f,he] using hn.trans (hm (mem_Ici.mpr le_rfl) hp hp)

def feynR (x h t : ℝ) := (1-t)*h/√(t*(1+(1-t)*x))
def feynIntegrand (x h t : ℝ) := (1+feynR x h t*arctan (feynR x h t))/(1+(1-t)*x)
def feynMajorant (x t : ℝ) := 1+(√(√x))^3 * t^(-(3/4:ℝ))

lemma quarter_cube {t : ℝ} (ht : 0 ≤ t) : (√(√t))^3 = t^(3/4:ℝ) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow, ← Real.rpow_mul ht,
    ← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

lemma feyn_sqrt_product {x t r : ℝ} (ht : 0 < t)
    (hr : 0 ≤ r) (hle : r ≤ √x/√t) :
    r*arctan r ≤ (√(√x))^3*t^(-(3/4:ℝ)) := by
  calc
    _ ≤ (√x/√t) * √(√x/√t) := mul_le_mul hle ((atan_sqrt hr).trans
      (sqrt_le_sqrt hle)) (arctan_nonneg.mpr hr) (by positivity)
    _ = _ := by
      rw [Real.sqrt_div (Real.sqrt_nonneg x),
        Real.rpow_neg ht.le, ← quarter_cube ht.le, ← div_eq_mul_inv,← mul_div_mul_comm]
      rw [show √x*√(√x)=(√(√x))^3 by rw [pow_succ,Real.sq_sqrt (Real.sqrt_nonneg x)],
        show √t*√(√t)=(√(√t))^3 by rw [pow_succ,Real.sq_sqrt (Real.sqrt_nonneg t)]]

lemma feyn_pointwise {x h t : ℝ} (hx : 0 ≤ x) (hh : h ∈ Icc (0:ℝ) (√x))
    (ht : t ∈ Ioc (0:ℝ) 1) : 0 ≤ feynIntegrand x h t ∧
    feynIntegrand x h t ≤ feynMajorant x t := by
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  have hh₀ := hh.1
  have hd : 1 ≤ 1+(1-t)*x := le_add_of_nonneg_right (mul_nonneg ht₁ hx)
  have hr : 0 ≤ feynR x h t := by unfold feynR; positivity
  have hle : feynR x h t ≤ √x/√t := by
    unfold feynR
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact (show (1-t)*h ≤ h by nlinarith).trans hh.2
    exact sqrt_le_sqrt (le_mul_of_one_le_right ht₀.le hd)
  have hp := mul_nonneg hr (arctan_nonneg.mpr hr)
  unfold feynIntegrand feynMajorant
  exact ⟨by positivity, (div_le_self (by positivity) hd).trans
    (add_le_add_left (feyn_sqrt_product ht₀ hr hle) 1)⟩

lemma feyn_majorant_int (x : ℝ) :
    IntervalIntegrable (feynMajorant x) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, feynMajorant x t) = 1+4*(√(√x))^3 := by
  have h : IntervalIntegrable (fun t : ℝ => t^(-(3/4:ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi := h.const_mul ((√(√x))^3)
  unfold feynMajorant
  refine ⟨IntervalIntegrable.add intervalIntegral.intervalIntegrable_const hi, ?_⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num)),
    intervalIntegral.integral_const,Real.zero_rpow (by norm_num)]
  norm_num
  ring

lemma feyn_integrable {x h : ℝ} (hx : 0 ≤ x) (hh : h ∈ Icc (0:ℝ) (√x)) :
    IntervalIntegrable (feynIntegrand x h) volume 0 1 := by
  apply (feyn_majorant_int x).1.mono_fun'
  · have hr : Measurable (feynR x h) := by unfold feynR; fun_prop
    have ha := Real.continuous_arctan.measurable.comp hr
    unfold feynIntegrand
    exact (Measurable.div (measurable_const.add (hr.mul ha)) (by fun_prop)).aestronglyMeasurable
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hi := feyn_pointwise hx hh ht
  simpa [Real.norm_eq_abs,abs_of_nonneg hi.1] using hi.2

lemma feyn_polynomial {y : ℝ} (hy : 0 ≤ y) :
    (1-15*y^4)*(1+4*y^3) ≤ 1+1/125 := by
  have h : 0 ≤ (5*y-1)^2*(75*y^2+10*y+1) := by positivity
  linarith [show 0 ≤ y^7 by positivity]

theorem light_feynman {x h l : ℝ} (hx : 0 ≤ x) (hh : h ∈ Icc (0:ℝ) (√x))
    (hl : 0 ≤ l) (hl' : 30*x ≤ 1-l^2) :
    l * (∫ t in (0:ℝ)..1, feynIntegrand x h t) ≤ 1+1/125 := by
  have hv := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 1)
    (feyn_integrable hx hh) (feyn_majorant_int x).1
    (fun t ht => (feyn_pointwise (t:=t) hx hh ⟨ht.1,ht.2.le⟩).2)
  rw [(feyn_majorant_int x).2] at hv
  have hlin : l ≤ 1-15*x := by nlinarith [sq_nonneg (1-l)]
  have he : (√(√x))^4=x := by
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg x),Real.sq_sqrt hx]
  have hp := feyn_polynomial (Real.sqrt_nonneg (√x))
  rw [he] at hp
  exact (mul_le_mul_of_nonneg_left hv hl).trans
    ((mul_le_mul_of_nonneg_right hlin (by positivity)).trans hp)

end
end Stability

