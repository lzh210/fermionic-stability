import Stability.TrioUnique

/-! A finite partial-wave witness and its dilation. In the convention
below the squared charge norm has degree three. The zero-shift charge
form has degree four. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 710000

def trioDilate (s : ℝ) (u : Vector3) (x : Momentum) := u (s⁻¹ • x)

variable {a α s : ℝ} {u : Momentum → ℂ}

lemma trio_component_initial {R : ℝ} (hR : 1 < R) (i : Fin 3) :
    TrioInitial (packetComponent R i) := by
  have hd := component_domain hR i
  apply trio_initial_iff.mpr
  refine ⟨hd,hd.2.mono' (hd.1.norm.pow_const _).aestronglyMeasurable ?_⟩
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ annulus 1 R
  · exact le_mul_of_one_le_left (sq_nonneg _) hp.1
  simp [packetComponent,shell_weight_off hp]

theorem trio_homogeneous_negative (h : CriticalRatio α) (ha : 0 < a) (hb : a < 1)
    (hr : α < a/(1-a)) :
    ∃ u : Momentum → ℂ, TrioInitial u ∧ bareCost a u + physicalValue a 0 u < 0 := by
  have ht : 1 < angularNorm a := by
    obtain ⟨r,⟨hp,he⟩,_⟩ := root_exists_unique
    rw [(critical_ratio_characterization hp he α).mp h] at hr
    exact lt_of_not_ge (fun hq => hr.not_ge ((angular_threshold hp he ha hb).mp hq))
  obtain ⟨R,hR,hg⟩ := component_strict_gain ha hb zero_lt_one ht
  rw [one_mul] at hg
  by_contra! hh
  exact hg.not_ge (Finset.sum_le_sum fun i _ => by
    linarith only [hh _ (trio_component_initial hR i)])

lemma trio_dilate_apply (hs : 0 < s) (u : Vector3) (x : Momentum) :
    trioDilate s u (s • x) = u x := by rw [trioDilate,inv_smul_smul₀ hs.ne']

lemma trio_dilate_initial (hs : 0 < s) (hu : TrioInitial u) : TrioInitial (trioDilate s u) := by
  obtain ⟨hd,hi⟩ := trio_initial_iff.mp hu
  have hm := hu.1
  apply trio_initial_iff.mpr
  refine ⟨⟨by unfold trioDilate; fun_prop,?_⟩,?_⟩
  · apply (integrable_comp_smul_iff volume _ hs.ne').mp
    simp only [trio_dilate_apply hs,norm_smul,Real.norm_of_nonneg hs.le,mul_assoc]
    exact hd.2.const_mul _
  apply (integrable_comp_smul_iff volume _ hs.ne').mp
  simpa only [trio_dilate_apply hs] using hi

lemma trio_dilate_mass (hs : 0 < s) (u : Vector3) :
    massNorm (trioDilate s u) = s^3 * massNorm u := by
  have hh (x : Momentum) : ‖trioDilate s u (s • x)‖^2 = 1*‖u x‖^2 := by
    rw [trio_dilate_apply hs,one_mul]
  unfold massNorm
  rw [integral_dilate hs _ _ 1 hh,mul_one,finrank_euclideanSpace,Fintype.card_fin]

lemma trio_dilate_bare (hs : 0 < s) (a : ℝ) (u : Vector3) :
    bareCost a (trioDilate s u) = s^4 * bareCost a u := by
  have hh (x : Momentum) : √(1-a^2)*‖s • x‖*‖trioDilate s u (s • x)‖^2 =
      s*(√(1-a^2)*‖x‖*‖u x‖^2) := by
    rw [trio_dilate_apply hs,norm_smul,Real.norm_of_nonneg hs.le]
    ring
  unfold bareCost singleCost
  rw [integral_dilate hs _ _ s hh,finrank_euclideanSpace,Fintype.card_fin]
  ring

lemma trio_dilate_mixed (hs : 0 < s) (a : ℝ) (u : Vector3) (p : Pair3) :
    mixedPair (physicalSingle a 0) (trioDilate s u) (trioDilate s u) (s • p) =
    (s^2)⁻¹ * mixedPair (physicalSingle a 0) u u p := by
  have he : trioEnergy a 0 (s • p) = s^2 * trioEnergy a 0 p := by
    simp only [trioEnergy,trimerKinetic,Prod.smul_fst,Prod.smul_snd,
      norm_smul,Real.norm_of_nonneg hs.le,real_inner_smul_left,real_inner_smul_right]
    ring
  simp only [mixedPair,physical_single_formula,he,Prod.smul_fst,Prod.smul_snd,
    trio_dilate_apply hs,div_eq_mul_inv,mul_inv_rev]
  ring

lemma trio_dilate_physical (ha : 0 < a) (hb : a < 1) (hs : 0 < s) (hu : TrioInitial u) :
    physicalValue a 0 (trioDilate s u) = s^4*physicalValue a 0 u := by
  have hv := (form_mixed (physical_absolute ha hb le_rfl (trio_initial_iff.mp hu).1)).2
  have hv' := (form_mixed (physical_absolute ha hb le_rfl
    (trio_initial_iff.mp (trio_dilate_initial hs hu)).1)).2
  letI : Measure.IsAddHaarMeasure (volume : Measure Pair3) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Momentum) (volume : Measure Momentum)
  have he : Module.finrank ℝ Pair3 = 6 := by simp [Pair3,Momentum,Module.finrank_prod]
  rw [physicalValue,physicalValue,hv,hv',← Measure.volume_eq_prod,
    integral_dilate hs _ _ _ (trio_dilate_mixed hs a u),he]
  field_simp

theorem trio_negative_charge (h : CriticalRatio α) (P : LabPoint) (hr : α < P.a/(1-P.a))
    (ν : ℝ) : ∃ u : Momentum → ℂ, TrioInitial u ∧ trioT P.a P.μ u + ν*massNorm u < 0 := by
  obtain ⟨u,hu,hn⟩ := trio_homogeneous_negative h P.pos P.small hr
  let w := -(bareCost P.a u+physicalValue P.a 0 u)
  let q := (2*√P.μ+ν)*massNorm u
  have hw : 0 < w := neg_pos.mpr hn
  let s := (|q|+1)/w
  have hs : 0 < s := by unfold s; positivity
  have hv := trio_dilate_initial hs hu
  refine ⟨trioDilate s u,hv,?_⟩
  have hq : q < s*w := by
    rw [show s*w = |q|+1 from div_mul_cancel₀ _ hw.ne']
    linarith only [le_abs_self q]
  refine (add_le_add (trio_zero_limit P.pos P.small P.shift hv) le_rfl).trans_lt ?_
  rw [trio_dilate_bare hs,trio_dilate_physical P.pos P.small hs hu,trio_dilate_mass hs]
  unfold q w at hq
  linarith only [mul_lt_mul_of_pos_left hq (by positivity : 0 < s^3)]

end
end Stability

