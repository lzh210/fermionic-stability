import Stability.HamiltonianSharp

/-! The optimal dimensionless lower bound of the four-body charge form. Its defining set is bounded at every mass and nonempty exactly in the stable interval. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


def ChargePrice (P : LabPoint) (c : ℝ) : Prop :=
  ∀ u : Site → ℂ, Initial u → c*√P.μ*massNorm u ≤ labT P u

def chargeEdge (P : LabPoint) := sSup {c : ℝ | ChargePrice P c}

lemma positive_initial_charge : ∃ u : Site → ℂ, Initial u ∧ 0 < massNorm u := by
  let B := Metric.ball (0:Site) 1
  let u := B.indicator (fun _ => (1:ℂ))
  have hb : MeasurableSet B := measurableSet_ball
  have hu : Initial u := by
    refine ⟨measurable_const.indicator hb,?_⟩
    have hc : Continuous initialWeight := by unfold initialWeight; fun_prop
    have hi : IntegrableOn initialWeight B :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall
    apply (hi.integrable_indicator hb).congr
    filter_upwards with q
    by_cases h : q ∈ B <;> simp [u,h]
  refine ⟨u,hu,?_⟩
  have he : (fun q => ‖u q‖^2) = B.indicator (fun _ => (1:ℝ)) := by
    funext q
    by_cases h : q ∈ B <;> simp [u,h]
  rw [massNorm,he,integral_indicator hb,setIntegral_const,smul_eq_mul,mul_one,measureReal_def]
  letI : Measure.IsOpenPosMeasure (volume : Measure Site) :=
    Measure.prod.instIsOpenPosMeasure (μ := (volume : Measure Momentum))
      (ν := (volume : Measure (Momentum × Momentum)))
  exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos (volume : Measure Site) ⟨0,Metric.mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne

variable {P R : LabPoint} {ν c d : ℝ}

lemma charge_price_bdd (P : LabPoint) : BddAbove {c : ℝ | ChargePrice P c} := by
  obtain ⟨u,hu,hp⟩ := positive_initial_charge
  refine ⟨labT P u / (√P.μ * massNorm u),?_⟩
  intro c hc
  have hm := P.shift
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← mul_assoc]
  exact hc u hu

lemma charge_price_down (h : ChargePrice P c) (hd : d ≤ c) : ChargePrice P d := by
  intro u hu
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
    (mass_norm_nonneg _)).trans (h u hu)

lemma base_price (h : ChargeLower P) : ChargePrice P (1/50) := by
  intro u hu
  linarith only [h u hu]

lemma price_le_edge (h : ChargePrice P c) : c ≤ chargeEdge P :=
  le_csSup (charge_price_bdd P) h

theorem charge_edge_price (h : ChargeLower P) : ChargePrice P (chargeEdge P) := by
  intro u hu
  have hm := P.shift
  rcases (mass_norm_nonneg u).eq_or_lt with he|hp
  · rw [← he,mul_zero]
    exact charge_lower_nonneg h hu
  rw [mul_assoc,← le_div_iff₀ (by positivity)]
  apply csSup_le (show {d : ℝ | ChargePrice P d}.Nonempty from ⟨_,base_price h⟩)
  intro d hd
  rw [le_div_iff₀ (by positivity),← mul_assoc]
  exact hd u hu

theorem charge_edge_iff (h : ChargeLower P) (c : ℝ) :
    ChargePrice P c ↔ c ≤ chargeEdge P :=
  ⟨price_le_edge,charge_price_down (charge_edge_price h)⟩

theorem charge_edge_pos (h : ChargeLower P) : 0 < chargeEdge P :=
  lt_of_lt_of_le (by norm_num) (price_le_edge (base_price h))

lemma price_change (ha : R.a=P.a) (hc : ChargePrice P c) : ChargePrice R c := by
  have hp := P.shift
  have hr := R.shift
  let s := √P.μ/√R.μ
  have hs : 0 < s := by unfold s; positivity
  have he : dilatePoint R hs = P := by
    have hμ : s^2*R.μ=P.μ := by
      rw [show s=√P.μ/√R.μ from rfl,div_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hr.le]
      field_simp
    cases P
    cases R
    simp only [dilatePoint,withShift] at *
    congr
  intro u hu
  have hh := hc _ (initial_dilate hs hu)
  rw [dilate_charge_norm hs,← he,dilate_T] at hh
  have hv : √(dilatePoint R hs).μ=s*√R.μ := by
    rw [dilatePoint,withShift,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  rw [hv] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [hh]

theorem charge_edge_change (ha : R.a=P.a) : chargeEdge R = chargeEdge P := by
  unfold chargeEdge
  congr 1
  exact Set.ext fun _ => ⟨price_change ha.symm,price_change ha⟩

theorem charge_price_bound_iff (P : LabPoint) (ν : ℝ) :
    BoundAt P ν (-P.μ) ↔ ChargePrice P (-ν/√P.μ) := by
  have hh := Real.sqrt_pos.mpr P.shift
  rw [bound_at_shift_iff (P:=P) (R:=P) rfl,ChargePrice,div_mul_cancel₀ _ hh.ne']
  exact forall_congr' fun _ => forall_congr' fun _ => by rw [neg_mul];constructor <;> intro <;> linarith

theorem price_nonempty_iff (P : LabPoint) :
    (∃ c, ChargePrice P c) ↔ ChargeLower P := by
  constructor
  · rintro ⟨c,hc⟩
    apply stable_charge_lower (ν:=-c*√P.μ)
    refine ⟨-P.μ,(charge_price_bound_iff P _).mpr ?_⟩
    rwa [← neg_mul,neg_neg,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr P.shift).ne']
  exact fun h => ⟨_,base_price h⟩


end
end Stability

