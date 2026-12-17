import Stability.Feynman
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The Feynman parameter and the two transverse and longitudinal
integrations, after passage to the indicated radial variables. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 1200000

theorem feynman_identity {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    (∫ t in (0:ℝ)..1, 2*t/(t*A+(1-t)*B)^3) = 1/(A^2*B) := by
  let f := fun t : ℝ => t^2/(B*(t*A+(1-t)*B)^2)
  have hpos (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : 0 < t*A+(1-t)*B := by
    rw [uIcc_of_le (by norm_num)] at ht
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h] using hb
    have hn := sub_nonneg.mpr ht.2
    positivity
  have der (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (2*t/(t*A+(1-t)*B)^3) t := by
    have hp := hpos t ht
    have h := hasDerivAt_id' t
    have hl := (h.mul_const A).add ((h.const_sub 1).mul_const B)
    have hd := (h.pow 2).div ((hl.pow 2).const_mul B)
      (by change B * (t*A+(1-t)*B)^2 ≠ 0; positivity)
    unfold f
    convert hd using 1
    norm_num
    field_simp
    ring
  have hi : ContinuousOn (fun t => 2*t/(t*A+(1-t)*B)^3) (uIcc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht => pow_ne_zero 3 (hpos t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der hi.intervalIntegrable]
  simp [f,mul_comm]

lemma transverse_integral {d : ℝ} (hd : 0 < d) :
    (∫ r in Ioi (0:ℝ), 2*π*r/(r^2+d)^3) = π/(2*d^2) := by
  let f := fun r : ℝ => -(π/2) / (r^2+d)^2
  have der (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt f (2*π*r/(r^2+d)^3) r := by
    have h := hasDerivAt_id' r
    have hh := (hasDerivAt_const r (-(π/2))).div (((h.pow 2).add_const d).pow 2)
      (by dsimp; positivity)
    unfold f
    convert hh using 1
    norm_num
    field_simp
  have hd' : Tendsto (fun r : ℝ => r^2+d) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_right hd.le)
      (tendsto_pow_atTop (by norm_num))
  have hlim : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hd')
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' der
    (fun r hr => by have h0 : 0 < r := hr; positivity) hlim
  rw [h]
  simp [f]
  ring

def lineTerm (c t : ℝ) := |t+c|/(1+t^2)^2
def linePrimitive (c t : ℝ) := ((c*t-1)/(1+t^2)+c*arctan t)/2

lemma line_deriv (c t : ℝ) (ht : t ∈ Ici (-c)) :
    HasDerivAt (linePrimitive c) (lineTerm c t) t := by
  have h := hasDerivAt_id' t
  have hv := ((((h.const_mul c).sub_const 1).div ((h.pow 2).const_add 1)
    (by dsimp; positivity)).add ((hasDerivAt_arctan t).const_mul c)).div_const 2
  have hp := mem_Ici.mp ht
  rw [lineTerm,abs_of_nonneg (by linarith : 0 ≤ t+c)]
  unfold linePrimitive
  convert hv using 1
  norm_num
  field_simp
  ring

lemma line_limit (c : ℝ) : Tendsto (linePrimitive c) atTop (𝓝 (c*(π/2)/2)) := by
  have hv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₁ := ((hv.const_mul c).sub (hv.pow 2)).div ((hv.pow 2).add_const 1)
    (by norm_num)
  have he : Tendsto (fun t : ℝ => (c*t-1)/(1+t^2)) atTop (𝓝 0) := by
    norm_num at h₁
    apply h₁.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp
    field_simp
  have h₂ := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  simpa [linePrimitive] using (he.add (h₂.const_mul c)).div_const 2

lemma line_half (c : ℝ) :
    IntegrableOn (lineTerm c) (Ioi (-c)) ∧
    (∫ t in Ioi (-c), lineTerm c t) = (1+c*(π/2+arctan c))/2 := by
  have hp (t : ℝ) (_ : t ∈ Ioi (-c)) : 0 ≤ lineTerm c t := by unfold lineTerm; positivity
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (line_deriv c) hp (line_limit c)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (line_deriv c) hp (line_limit c), ?_⟩
  rw [h,linePrimitive,arctan_neg]
  field_simp
  ring

lemma line_integral (c : ℝ) :
    (∫ t : ℝ, lineTerm c t) = 1+c*arctan c := by
  have he : (fun t => lineTerm c (-t)) = lineTerm (-c) := by
    ext t
    dsimp [lineTerm]
    rw [show -t+c=-(t+-c) by ring,abs_neg,neg_sq]
  have he' : (fun t => lineTerm (-c) (-t)) = lineTerm c := by
    ext t
    dsimp [lineTerm]
    rw [show -t+-c=-(t+c) by ring,abs_neg,neg_sq]
  have hi : IntegrableOn (lineTerm c) (Iic (-c)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact he' ▸ (line_half (-c)).1.comp_neg_Iio
  rw [← intervalIntegral.integral_Iic_add_Ioi hi (line_half c).1,
    ← integral_comp_neg_Ioi c (lineTerm c)]
  have hl := (line_half (-c)).2
  rw [neg_neg] at hl
  rw [he,hl,(line_half c).2,arctan_neg]
  ring

theorem longitudinal_integral {d : ℝ} (hd : 0 < d) (c : ℝ) :
    (∫ t : ℝ, |t+c|/(t^2+d)^2) = (1+(c/√d)*arctan (c/√d))/d := by
  have hp := Real.sqrt_pos_of_pos hd
  have hs := Real.sq_sqrt hd.le
  let f := fun t : ℝ => |t+c|/(t^2+d)^2
  have he : (fun x => lineTerm (c/√d) ((√d)⁻¹*x)) = fun x => (√d)^3 * f x := by
    ext x
    dsimp [lineTerm, f]
    rw [← div_eq_inv_mul, ← add_div,abs_div,abs_of_pos hp]
    field_simp
    simp only [hs]
    ring
  have hl := Measure.integral_comp_inv_mul_left (lineTerm (c/√d)) (√d)
  rw [he,integral_const_mul,line_integral,abs_of_pos hp,smul_eq_mul] at hl
  rw [pow_succ,hs] at hl
  change (∫ t, f t) = _
  rw [eq_div_iff hd.ne']
  apply mul_left_cancel₀ hp.ne'
  linarith

/-- After translation, the polar integration in the plane perpendicular
to the selected unit vector is innermost. -/
def feynIterated (x h t : ℝ) :=
  2*t*∫ v : ℝ, |v+(1-t)*h| *
    (∫ r in Ioi (0:ℝ), 2*π*r/(r^2+(v^2+t*(1+(1-t)*x)))^3)

lemma feyn_iterated_eq {x t : ℝ} (hx : 0 ≤ x) (h : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    feynIterated x h t = π*feynIntegrand x |h| t := by
  let d := t*(1+(1-t)*x)
  have hp := ht.1
  have hn := sub_nonneg.mpr ht.2
  have hd : 0 < d := by unfold d; positivity
  let c := (1-t)*h
  have hv (v : ℝ) : |v+c| * (∫ r in Ioi (0:ℝ), 2*π*r/(r^2+(v^2+d))^3) =
      (π/2)*(|v+c|/(v^2+d)^2) := by
    rw [transverse_integral (by positivity)]
    field_simp
  have eqv : c/√d*arctan (c/√d) = feynR x |h| t * arctan (feynR x |h| t) := by
    have hq : feynR x |h| t = |c/√d| := by
      rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [feynR,c,d]
      rw [abs_mul,abs_of_nonneg hn]
    rw [hq]
    rcases le_total (0:ℝ) (c/√d) with hl|hl
    · rw [abs_of_nonneg hl]
    rw [abs_of_nonpos hl,arctan_neg,neg_mul_neg]
  change 2*t*(∫ v : ℝ, |v+c| *(∫ r in Ioi (0:ℝ), 2*π*r/(r^2+(v^2+d))^3)) = _
  simp_rw [hv]
  rw [integral_const_mul,longitudinal_integral hd c,eqv,feynIntegrand]
  unfold d
  field_simp

theorem feyn_iterated_bound {x h l : ℝ} (hx : 0 ≤ x) (hh : h^2 ≤ x)
    (hl : 0 ≤ l) (hl' : 30*x ≤ 1-l^2) :
    l * (∫ t in (0:ℝ)..1, feynIterated x h t) ≤ π*(1+1/125) := by
  have he : (∫ t in (0:ℝ)..1, feynIterated x h t) =
      π*(∫ t in (0:ℝ)..1, feynIntegrand x |h| t) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact setIntegral_congr_fun measurableSet_Ioc (fun _ ht => feyn_iterated_eq hx h ht)
  have ha : |h| ≤ √x := by rw [Real.le_sqrt (abs_nonneg h) hx,sq_abs]; exact hh
  rw [he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (light_feynman hx ⟨abs_nonneg h,ha⟩ hl hl') pi_pos.le

end
end Stability

