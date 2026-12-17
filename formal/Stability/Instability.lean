import Stability.PacketSum

/-! Sharp supercritical instability for the laboratory form.
The endpoint lower estimate is not used here. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 950000

lemma negative_packet_integral {f : Packet → ℝ} {ε : ℝ} (hp : 0 < ε)
    (hi : Integrable ((packetBall ε).indicator f))
    (hf : ∀ y ∈ packetBall ε, f y < 0) :
    (∫ y, (packetBall ε).indicator f y) < 0 := by
  let g := fun y => -((packetBall ε).indicator f y)
  have hn : 0 ≤ g := by
    intro y
    change 0 ≤ -((packetBall ε).indicator f y)
    by_cases h : y ∈ packetBall ε
    · rw [Set.indicator_of_mem h]
      exact (neg_pos.mpr (hf y h)).le
    simp [h]
  have hs : packetBall ε ⊆ Function.support g := by
    intro y hy
    change -((packetBall ε).indicator f y) ≠ 0
    rw [Set.indicator_of_mem hy]
    exact (neg_pos.mpr (hf y hy)).ne'
  have hh := (integral_pos_iff_support_of_nonneg hn hi.neg).mpr
    ((packet_ball_measure hp).trans_le (measure_mono hs))
  unfold g at hh
  rwa [integral_neg,neg_pos] at hh

lemma packet_projected_negative (P : LabPoint) {R ε : ℝ} (hR : 1 < R) (hp : 0 < ε)
    (hε : ε < 1) (hf : ∀ y : Packet, ‖y‖ < ε → packetCost P.a R (y,P.μ) < 0) :
    (∑ i, ∫ q, packetUpper P R ε i q) -
      1/(2*π^2)*(∑ i, ∫ x, packetHeavy P R ε i x) < 0 := by
  obtain ⟨hi,hD⟩ := packet_upper_projection P hR hε
  obtain ⟨hj,hG⟩ := packet_heavy_projection P hR hε
  let f := (packetBall ε).indicator (fun y => ∫ p, packetDiagonal P.a R (y,P.μ) p)
  let g := (packetBall ε).indicator (fun y => ∫ x, packetGain P.a R (y,P.μ) x)
  let l := fun y => packetCost P.a R (y,P.μ)
  have he : (packetBall ε).indicator l = fun y => f y - 1/(2*π^2)*g y := by
    funext y
    by_cases h : y ∈ packetBall ε
    · simp [h,f,g,l,packetCost]
    simp [h,f,g]
  have hh : Integrable ((packetBall ε).indicator l) := by
    rw [he]; exact hi.sub (hj.const_mul _)
  have hv := negative_packet_integral hp hh fun y hy => hf y ((packet_ball_mem ε y).mp hy)
  rw [he,integral_sub (f:=f) (g:=fun y => 1/(2*π^2)*g y) hi (hj.const_mul _),
    integral_const_mul] at hv
  rw [hD,hG]
  exact hv

lemma packet_one_negative (P : LabPoint) {R ε : ℝ} (hR : 1 < R) (hp : 0 < ε)
    (hε : ε < 1) (hf : ∀ y : Packet, ‖y‖ < ε → packetCost P.a R (y,P.μ) < 0) :
    ∃ i, labT P (packetTrial R ε i) < 0 := by
  have hh := packet_projected_negative P hR hp hε hf
  by_contra! he
  rw [Finset.mul_sum,← Finset.sum_sub_distrib] at hh
  apply hh.not_ge
  exact Finset.sum_nonneg fun i _ => (he i).trans (upper_projection P (packet_initial hR hε i))

theorem supercritical_charge {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (P : LabPoint) (h : ratio r < P.a/(1-P.a)) :
    ∃ (Q : LabPoint) (u : Site → ℂ), Q.a = P.a ∧ Initial u ∧ labT Q u < 0 := by
  obtain ⟨R,ε,μ,hR,hp,hε,hμ,hf⟩ := packet_negative hr he P.pos P.small h
  let Q := withShift P μ hμ
  obtain ⟨i,hi⟩ := packet_one_negative Q hR hp hε hf
  exact ⟨Q,packetTrial R ε i,rfl,packet_initial hR hε i,hi⟩

/-- Above the trimer threshold, the full four-particle laboratory form
has arbitrarily negative values on normalized antisymmetric states for
every fixed real coupling and every positive auxiliary shift. -/
theorem supercritical_unbounded {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (P : LabPoint) (h : ratio r < P.a/(1-P.a)) (ν : ℝ) : Unbounded P ν := by
  obtain ⟨Q,u,ha,hu,hn⟩ := supercritical_charge hr he P h
  exact negative_charge_unbounded ha.symm hu hn ν

theorem reciprocal_unbounded {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (P : LabPoint) (h : P.a/(1-P.a) < 1/ratio r) (ν : ℝ) : Unbounded P ν := by
  have hp : 0 < ratio r := by linarith [(root_bound hr he).1]
  have hq : ratio r < (reciprocal P).a/(1-(reciprocal P).a) := by
    dsimp [reciprocal]
    rw [sub_sub_cancel,lt_div_iff₀ P.pos]
    linarith [(div_lt_div_iff₀ (sub_pos.mpr P.small) hp).mp h]
  obtain ⟨Q,u,ha,hu,hn⟩ := supercritical_charge hr he (reciprocal P) hq
  have hs : P.a = (reciprocal Q).a := by
    dsimp [reciprocal] at ha ⊢
    linarith
  apply negative_charge_unbounded hs (initial_species hu) _ ν
  rwa [species_T]

theorem necessary_interval {r : ℝ} (hr : 0 < r) (he : row r = 1)
    {P : LabPoint} {ν : ℝ} (h : Stable P ν) :
    P.a/(1-P.a) ∈ Icc (1/ratio r) (ratio r) :=
  ⟨le_of_not_gt fun h' => unstable_of_unbounded (reciprocal_unbounded hr he P h' ν) h,
   le_of_not_gt fun h' => unstable_of_unbounded (supercritical_unbounded hr he P h' ν) h⟩

/-- Exact threshold conditional only on the critical unit-shift charge bound. -/
theorem threshold_from_unit {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (hc : CriticalUnit r) (P : LabPoint) (ν : ℝ) :
    Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/ratio r) (ratio r) := by
  refine ⟨necessary_interval hr he,fun h => ?_⟩
  exact ⟨_,stability_from_unit hr he hc h.1 h.2 ν⟩

end
end Stability
