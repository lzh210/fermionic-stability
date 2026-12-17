import Stability.PacketCoordinates

/-! Summing over the three Cartesian charges recovers exactly the
scalar-product numerator. Fubini is applied to integrable laboratory
terms before the terms are restricted to the packet. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 820000

lemma packet_projection {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure Y)] {T : Packet × Y → X}
    (ht : MeasurePreserving T volume volume) (he : MeasurableEmbedding T)
    {ε : ℝ} {F : Fin 3 → X → ℝ} (hi : ∀ i, Integrable (F i)) {d : Packet → Y → ℝ}
    (hon : ∀ y ∈ packetBall ε, ∀ p, (∑ i, F i (T (y,p))) = d y p)
    (hoff : ∀ y ∉ packetBall ε, ∀ p, (∑ i, F i (T (y,p))) = 0) :
    Integrable ((packetBall ε).indicator (fun y => ∫ p, d y p)) ∧
      (∑ i, ∫ x, F i x) = ∫ y, (packetBall ε).indicator (fun v => ∫ p, d v p) y := by
  let G := fun x => ∑ i, F i x
  have hg : Integrable G := integrable_finset_sum _ fun i _ => hi i
  have hh : Integrable (fun z => G (T z)) (volume.prod volume) :=
    ht.integrable_comp_of_integrable hg
  have hv : (packetBall ε).indicator (fun y => ∫ p, d y p) =
      fun y => ∫ p, G (T (y,p)) := by
    funext y
    by_cases h : y ∈ packetBall ε
    · rw [Set.indicator_of_mem h]
      exact integral_congr_ae (Eventually.of_forall fun p => (hon y h p).symm)
    rw [Set.indicator_of_notMem h]
    simp only [G,hoff y h,integral_zero]
  rw [hv]
  refine ⟨hh.integral_prod_left,?_⟩
  rw [← integral_finset_sum _ (fun i _ => hi i),← integral_prod _ hh,
    ← Measure.volume_eq_prod]
  exact (ht.integral_comp he G).symm

lemma packet_component_sq (R : ℝ) (p : Momentum) :
    (∑ i, ‖packetComponent R i p‖^2) = ‖p‖^2*(shellWeight 1 R p)^2 := by
  simp only [packetComponent,Complex.norm_real,norm_mul,mul_pow,← Finset.sum_mul,
    Real.norm_eq_abs,sq_abs]
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

lemma packet_component_prod (R : ℝ) (p t : Momentum) :
    (∑ i, (conj (packetComponent R i p)*packetComponent R i t).re) =
      ⟪p,t⟫*shellWeight 1 R p*shellWeight 1 R t := by
  rw [PiLp.inner_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [packetComponent,RCLike.inner_apply]
  ring

def packetUpper (P : LabPoint) (R ε : ℝ) (i : Fin 3) :=
  upperDensity P (packetTrial R ε i)

def packetHeavy (P : LabPoint) (R ε : ℝ) (i : Fin 3) :=
  heavyGain P (packetTrial R ε i)

lemma packet_upper_projection (P : LabPoint) {R ε : ℝ} (hR : 1 < R) (hε : ε < 1) :
    Integrable ((packetBall ε).indicator (fun y => ∫ p, packetDiagonal P.a R (y,P.μ) p)) ∧
    (∑ i, ∫ q, packetUpper P R ε i q) = ∫ y, (packetBall ε).indicator
      (fun v => ∫ p, packetDiagonal P.a R (v,P.μ) p) y := by
  apply packet_projection preserving_packet packetMap.measurableEmbedding
    (F:=packetUpper P R ε) (d:=fun y => packetDiagonal P.a R (y,P.μ))
    (fun i => upper_density_integrable P (packet_initial hR hε i))
  · intro y hy p
    change (∑ i, packetUpper P R ε i (packetSite y p)) = _
    simp only [packetUpper,upperDensity,packet_D_identity,packet_trial_on hy,
      ← Finset.mul_sum,packet_component_sq]
    rfl
  intro y hy p
  change (∑ i, packetUpper P R ε i (packetSite y p)) = _
  simp [packetUpper,upperDensity,packet_trial_off hy]

lemma packet_heavy_projection (P : LabPoint) {R ε : ℝ} (hR : 1 < R) (hε : ε < 1) :
    Integrable ((packetBall ε).indicator (fun y => ∫ x, packetGain P.a R (y,P.μ) x)) ∧
    (∑ i, ∫ t, packetHeavy P R ε i t) = ∫ y, (packetBall ε).indicator
      (fun v => ∫ x, packetGain P.a R (v,P.μ) x) y := by
  apply packet_projection preserving_packet_lab packet_lab_embedding
    (F:=packetHeavy P R ε) (d:=fun y => packetGain P.a R (y,P.μ))
    (fun i => heavy_gain_integrable P (packet_initial hR hε i))
  · intro y hy x
    change (∑ i, packetHeavy P R ε i (packetLab y x)) = _
    simp only [packetHeavy,heavyGain,labTerm,packet_E_identity,packet_site_left,packet_site_right,
      packet_trial_on hy,Complex.smul_re,smul_eq_mul,Finset.sum_neg_distrib,
      ← Finset.mul_sum,packet_component_prod,packetGain]
    ring
  intro y hy x
  change (∑ i, packetHeavy P R ε i (packetLab y x)) = _
  simp [packetHeavy,heavyGain,labTerm,packet_site_left,packet_trial_off hy]

end
end Stability
