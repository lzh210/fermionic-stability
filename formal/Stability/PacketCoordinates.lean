import Stability.PacketLimit
import Stability.LabAllowance

/-! The packet variables preserve Lebesgue measure. The heavy swap
only exchanges the two remaining variables p and t. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def packetMap : Packet × Momentum ≃ᵐ Site where
  toFun z := packetSite z.1 z.2
  invFun q := (packetOf q,q.2.1)
  left_inv := by intro z; simp [packetSite,packetOf]
  right_inv := by intro q; simp [packetSite,packetOf]
  measurable_toFun := by
    change Measurable (fun z : Packet × Momentum => packetSite z.1 z.2)
    unfold packetSite; fun_prop
  measurable_invFun := by
    change Measurable (fun q : Site => (packetOf q,q.2.1))
    unfold packetOf; fun_prop

lemma preserving_packet : MeasurePreserving packetMap volume volume := by
  let m : Measure Momentum := volume
  have h := measurePreserving_prodAssoc m m m
  have hs : MeasurePreserving Prod.swap (m.prod m) (m.prod m) := Measure.measurePreserving_swap
  have hid := MeasurePreserving.id m
  have h₁ := (hid.prod hs).comp h
  have h₂ := (measurePreserving_sub_prod m m).prod hid
  exact h.comp (h₂.comp ((h.symm _).comp h₁))

def packetLab (y : Packet) (x : Momentum × Momentum) := labMap (packetSite y x.1,x.2)

lemma preserving_packet_lab :
    MeasurePreserving (Function.uncurry packetLab) volume volume := by
  have h := (measurePreserving_prodAssoc (volume : Measure Packet)
    (volume : Measure Momentum) (volume : Measure Momentum)).symm _
  exact preserving_lab_map.comp ((preserving_packet.prod (MeasurePreserving.id _)).comp h)

lemma packet_lab_embedding : MeasurableEmbedding (Function.uncurry packetLab) := by
  let e : Packet × (Momentum × Momentum) ≃ᵐ Lab :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((packetMap.prodCongr (MeasurableEquiv.refl _)).trans labMap)
  exact e.measurableEmbedding

lemma packet_site_left (y : Packet) (x : Momentum × Momentum) :
    site (packetLab y x) = packetSite y x.1 := lab_map_site _

lemma packet_site_right (y : Packet) (x : Momentum × Momentum) :
    site (heavySwap (packetLab y x)) = packetSite y x.2 := by
  change (x.1+(y.1-x.1-x.2),(x.2,y.2)) = (y.1-x.2,(x.2,y.2))
  congr 1
  abel

lemma packet_D_identity (P : LabPoint) (y : Packet) (p : Momentum) :
    labD P (packetSite y p) = packetD P.a (y,P.μ) p := by
  simp only [packetD,labD,packetSite,abs_of_pos P.shift]

lemma packet_E_identity (P : LabPoint) (y : Packet) (x : Momentum × Momentum) :
    labEnergy P (packetLab y x) = packetE P.a (y,P.μ) x := by
  simp only [packetE,abs_of_pos P.shift]
  rfl

local instance packetHaar : Measure.IsAddHaarMeasure (volume : Measure Packet) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure Momentum) (volume : Measure Momentum)

def packetBall (ε : ℝ) : Set Packet := Metric.ball 0 ε

lemma packet_ball_mem (ε : ℝ) (y : Packet) : y ∈ packetBall ε ↔ ‖y‖ < ε :=
  by rw [packetBall,Metric.mem_ball,dist_zero_right]

lemma measurable_packet_ball (ε : ℝ) : MeasurableSet (packetBall ε) := measurableSet_ball

lemma packet_ball_measure {ε : ℝ} (hε : 0 < ε) : 0 < volume (packetBall ε) :=
  Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self hε⟩

def packetComponent (R : ℝ) (i : Fin 3) (p : Momentum) : ℂ :=
  ((p i*shellWeight 1 R p : ℝ) : ℂ)

def packetTrial (R ε : ℝ) (i : Fin 3) (q : Site) : ℂ :=
  (packetBall ε).indicator (fun _ => packetComponent R i q.2.1) (packetOf q)

lemma packet_trial_on {ε : ℝ} {y : Packet} (hy : y ∈ packetBall ε)
    (R : ℝ) (i : Fin 3) (p : Momentum) :
    packetTrial R ε i (packetSite y p) = packetComponent R i p := by
  simp [packetTrial,packetSite,packetOf,hy]

lemma packet_trial_off {ε : ℝ} {y : Packet} (hy : y ∉ packetBall ε)
    (R : ℝ) (i : Fin 3) (p : Momentum) :
    packetTrial R ε i (packetSite y p) = 0 := by
  simp [packetTrial,packetSite,packetOf,hy]

lemma packet_trial_measurable (R ε : ℝ) (i : Fin 3) : Measurable (packetTrial R ε i) := by
  have he : packetTrial R ε i = (packetOf ⁻¹' packetBall ε).indicator
      (fun q => packetComponent R i q.2.1) := by
    funext q
    by_cases h : packetOf q ∈ packetBall ε
    · rw [packetTrial,Set.indicator_of_mem h,Set.indicator_of_mem (show q ∈ packetOf ⁻¹' packetBall ε from h)]
    rw [packetTrial,Set.indicator_of_notMem h,Set.indicator_of_notMem (show q ∉ packetOf ⁻¹' packetBall ε from h)]
  rw [he]
  have hm : Measurable packetOf := by unfold packetOf; fun_prop
  apply Measurable.indicator _ (hm (measurable_packet_ball ε))
  have := shell_weight_measurable 1 R
  unfold packetComponent
  fun_prop

lemma packet_weight_bound {y : Packet} {p : Momentum} (hy : ‖y‖ ≤ 1) (hp : 1 ≤ ‖p‖) :
    initialWeight (packetSite y p) ≤ 3*‖p‖ := by
  rw [Prod.norm_def,max_le_iff] at hy
  have hh : ‖y.1-p‖ ≤ 2*‖p‖ := by linarith [norm_sub_le y.1 p]
  apply Real.sqrt_le_iff.mpr
  dsimp only [packetSite]
  refine ⟨by positivity,?_⟩
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2,pow_le_pow_left₀ (norm_nonneg _) hy.2 2]

theorem packet_initial {R ε : ℝ} (hR : 1 < R) (hε : ε < 1) (i : Fin 3) :
    Initial (packetTrial R ε i) := by
  have hm := packet_trial_measurable R ε i
  refine ⟨hm,?_⟩
  have hi : Integrable ((packetBall ε).indicator (fun _ => (3:ℝ))) := by
    rw [integrable_indicator_iff (measurable_packet_ball ε)]
    exact integrableOn_const measure_ball_lt_top.ne
  have hj := (shell_weight_integral zero_lt_one hR).1
  apply (preserving_packet.integrable_comp_emb packetMap.measurableEmbedding).mp
  apply (hi.mul_prod hj).mono'
  · apply Measurable.aestronglyMeasurable
    exact (show Measurable (fun q => initialWeight q * ‖packetTrial R ε i q‖^2) by
      unfold initialWeight; fun_prop).comp packetMap.measurable
  filter_upwards with z
  rcases z with ⟨y,p⟩
  change ‖initialWeight (packetSite y p) * ‖packetTrial R ε i (packetSite y p)‖^2‖ ≤
    (packetBall ε).indicator (fun _ => (3:ℝ)) y * shellWeight 1 R p
  by_cases hy : y ∈ packetBall ε
  · rw [packet_trial_on hy,Set.indicator_of_mem hy,packetComponent,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,abs_of_nonneg (mul_nonneg
        (show 0 ≤ initialWeight (packetSite y p) from Real.sqrt_nonneg _) (sq_nonneg _))]
    by_cases hp : p ∈ annulus 1 R
    · have hb := packet_weight_bound (((packet_ball_mem ε y).mp hy).trans hε).le hp.1
      have ht := PiLp.norm_apply_le p i
      rw [Real.norm_eq_abs] at ht
      have hv := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at hv
      rw [mul_pow]
      apply (mul_le_mul hb (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
        (by positivity) (by positivity)).trans_eq
      rw [mul_assoc,shell_square]
    simp [shell_weight_off hp]
  simp [packet_trial_off hy,hy]

end
end Stability
