import Stability.SingleParity
import Stability.PacketSum

/-! Sharpness on the homogeneous three-body form. Both the norm and
the test sequence are expressed on the physical exchange kernel. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

def bareCost (c : ℝ) (u : Vector3) := singleCost (fun x => √(1-c^2)*‖x‖) u
def SingleEstimate (c A : ℝ) : Prop :=
  ∀ u : Vector3, SingleDomain u → -physicalValue c 0 u ≤ A * bareCost c u

variable {c A R : ℝ}

lemma angular_norm_positive (hc : 0 < c) (hc' : c < 1) : 0 < angularNorm c := by
  have hh : 0 < 1-c^2 := by nlinarith
  have ht : 0 < tangent c := by unfold tangent; positivity
  have h₂ := half_pos ht
  have hl : 0 ≤ row (tangent c/2) := by
    have he := poly_error 1 h₂.le
    norm_num [poly] at he
    have h₁ : 0 ≤ tangent c/2-arctan (tangent c/2) := by linarith
    unfold row; positivity
  rw [norm_eq_row hc hc']
  exact hl.trans_lt (row_strict h₂ ht (half_lt_self ht))

lemma bare_cost_radial (c : ℝ) : RadialCost (fun x => √(1-c^2)*‖x‖) := by
  constructor
  · intro S x
    rw [S.norm_map]
  intro u hu
  simp_rw [mul_assoc]
  exact hu.2.const_mul _

lemma bare_cost_nonneg (c : ℝ) (u : Vector3) : 0 ≤ bareCost c u :=
  integral_nonneg fun _ => by positivity

theorem single_estimate_upper (hc : 0 < c) (hc' : c < 1)
    {u : Vector3} (hu : SingleDomain u) {m : ℝ} (hm : 0 ≤ m) :
    -physicalValue c m u ≤ angularNorm c * bareCost c u := by
  have h := odd_scale_bound hc hc' hm (odd_domain hu inversion3)
    (odd_reversed inversion_involutive u)
  have he := single_gram hc hc' hm _ (even_domain hu inversion3).1
  have hv := mul_nonneg (angular_norm_positive hc hc').le
    (bare_cost_nonneg c (evenPart inversion3 u))
  rw [physical_parity hc hc' hm hu,bareCost,single_cost_split (bare_cost_radial c) hu inversion3]
  unfold bareCost at hv
  unfold singleValue at *
  linarith only [h,hv,he]

lemma component_domain (hR : 1 < R) (i : Fin 3) : SingleDomain (packetComponent R i) := by
  have hm : Measurable (packetComponent R i) := by
    have h := shell_weight_measurable 1 R
    unfold packetComponent
    fun_prop
  refine ⟨hm,?_⟩
  apply (shell_weight_integral zero_lt_one hR).1.mono'
    (measurable_norm.mul (hm.norm.pow_const _)).aestronglyMeasurable
  filter_upwards with p
  have hh : ‖packetComponent R i p‖^2 ≤ ∑ j, ‖packetComponent R j p‖^2 :=
    Finset.single_le_sum (f:=fun j => ‖packetComponent R j p‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖p‖*‖packetComponent R i p‖^2)]
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg p)).trans_eq
    (by rw [packet_component_sq,shell_square])

lemma component_cost (hR : 1 < R) (c : ℝ) :
    (∑ i, bareCost c (packetComponent R i)) = √(1-c^2)*(4*π*log R) := by
  unfold bareCost singleCost
  rw [← integral_finset_sum _ (fun i _ => (bare_cost_radial c).finite (component_domain hR i))]
  simp_rw [← Finset.mul_sum,packet_component_sq]
  exact (trimer_diag_integral c hR).2

lemma component_gain (hc : 0 < c) (hc' : c < 1) (hR : 1 < R) :
    (∑ i, -physicalValue c 0 (packetComponent R i)) =
      1/(2*π^2)*(∫ p, trimerGain c R p) := by
  have hi := fun i => form_mixed (physical_absolute hc hc' le_rfl (component_domain hR i))
  simp only [physicalValue,fun i => (hi i).2,Finset.sum_neg_distrib]
  rw [← integral_finset_sum _ (fun i _ => (hi i).1),← integral_neg,
    ← integral_const_mul,← Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards with p
  simp only [mixedPair,← Finset.mul_sum]
  have hh : (∑ i, (packetComponent R i p.1 * conj (packetComponent R i p.2)).re) =
      ⟪p.1,p.2⟫ * shellWeight 1 R p.1 * shellWeight 1 R p.2 := by
    rw [← packet_component_prod]
    simp only [packetComponent,Complex.conj_ofReal]
  rw [hh]
  simp only [physicalSingle,singleKernel,singleSquare,norm_neg,inner_neg_right,
    mul_neg,sub_neg_eq_add,add_zero,trimerGain,trimerKinetic,div_eq_mul_inv,mul_inv_rev]
  ring

lemma component_strict_gain (hc : 0 < c) (hc' : c < 1)
    (hA : 0 < A) (ha : A < angularNorm c) :
    ∃ R : ℝ, 1 < R ∧ A * (∑ i, bareCost c (packetComponent R i)) <
      ∑ i, -physicalValue c 0 (packetComponent R i) := by
  have hp : 0 < 1-c^2 := by nlinarith
  have hf := (ann_row_tendsto hc hc' norm_axis).eventually (lt_mem_nhds
    (mul_lt_mul_of_pos_left ha (show 0 < 2*π^2*√(1-c^2) by positivity)))
  obtain ⟨M,hM,hg⟩ := ((eventually_gt_atTop 1).and hf).exists
  obtain ⟨R,hR,hg'⟩ := gain_select_radius (by positivity) hg hM
  have hr : 1 < R := by nlinarith
  refine ⟨R,hr,?_⟩
  rw [component_cost hr,component_gain hc hc' hr,one_div,← div_eq_inv_mul,
    lt_div_iff₀ (show 0 < 2*π^2 by positivity)]
  linarith only [hg'.trans_le (trimer_gain_bound hc hc' hM hR)]

theorem single_estimate_iff (hc : 0 < c) (hc' : c < 1) (A : ℝ) :
    SingleEstimate c A ↔ angularNorm c ≤ A := by
  constructor
  · intro h
    by_contra! ha
    obtain ⟨B,hb,hb'⟩ := exists_between (max_lt ha (angular_norm_positive hc hc'))
    obtain ⟨R,hR,hg⟩ := component_strict_gain hc hc' (lt_of_le_of_lt (le_max_right _ _) hb) hb'
    apply hg.not_ge
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (h _ (component_domain hR i)).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb.le) (bare_cost_nonneg _ _)
  intro ha u hu
  exact (single_estimate_upper hc hc' hu le_rfl).trans
    (mul_le_mul_of_nonneg_right ha (bare_cost_nonneg _ _))

theorem exact_single_threshold {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hc : 0 < c) (hc' : c < 1) :
    (∀ (m : ℝ), 0 ≤ m → ∀ u : Momentum → ℂ, SingleDomain u →
      0 ≤ bareCost c u + physicalValue c m u) ↔ c/(1-c) ≤ ratio r := by
  rw [← angular_threshold hr he hc hc']
  constructor
  · intro h
    apply (single_estimate_iff hc hc' 1).mp
    intro u hu
    linarith only [h 0 le_rfl u hu]
  intro h m hm u hu
  have hh := (single_estimate_upper hc hc' hu hm).trans
    (mul_le_mul_of_nonneg_right h (bare_cost_nonneg c u))
  linarith

end
end Stability
