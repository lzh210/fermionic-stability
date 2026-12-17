import Stability.TrimerWitness
import Stability.Collapse

/-! Continuity of the projected laboratory integrals at zero spectator
momentum and zero shift. L = P + p is held fixed by the heavy swap.
A positive allowance for the other two exchanges is included. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 900000

abbrev Packet := Momentum × Momentum
abbrev PacketParam := Packet × ℝ

def packetSite (y : Packet) (p : Momentum) : Site := (y.1-p,(p,y.2))
def packetOf (q : Site) : Packet := (q.1+q.2.1,q.2.2)

def packetD (a : ℝ) (z : PacketParam) (p : Momentum) :=
  √(a*(1-a)*‖z.1.1-p‖^2 + (1-a)*‖p‖^2 + a*‖z.1.2‖^2 + |z.2|)

def packetE (a : ℝ) (z : PacketParam) (x : Momentum × Momentum) :=
  (1-a)*(‖x.2‖^2+‖x.1‖^2) + a*(‖z.1.1-x.1-x.2‖^2+‖z.1.2‖^2) + |z.2|

def packetDiagonal (a R : ℝ) (z : PacketParam) (p : Momentum) :=
  (packetD a z p + 2/a*‖z.1.2‖)*(‖p‖^2*(shellWeight 1 R p)^2)

def packetGain (a R : ℝ) (z : PacketParam) (x : Momentum × Momentum) :=
  -⟪x.1,x.2⟫*shellWeight 1 R x.1*shellWeight 1 R x.2 / packetE a z x

def packetCost (a R : ℝ) (z : PacketParam) :=
  (∫ p, packetDiagonal a R z p) - 1/(2*π^2)*(∫ x, packetGain a R z x)

variable {a R : ℝ}

lemma packet_param_bounds {z : PacketParam} (hz : ‖z‖ ≤ 1) :
    ‖z.1.1‖ ≤ 1 ∧ ‖z.1.2‖ ≤ 1 ∧ |z.2| ≤ 1 := by
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,max_le_iff,max_le_iff] at hz
  exact ⟨hz.1.1,hz.1.2,hz.2⟩

lemma packet_D_bound (ha : 0 < a) (hb : a < 1) {z : PacketParam} (hz : ‖z‖ ≤ 1)
    {p : Momentum} (hp : 1 ≤ ‖p‖) : packetD a z p ≤ 3*‖p‖ := by
  obtain ⟨hx,hy,ht⟩ := packet_param_bounds hz
  have h₁ : ‖z.1.1-p‖ ≤ 2*‖p‖ := by linarith [norm_sub_le z.1.1 p]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) (hy.trans hp) 2
  unfold packetD
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h₄ : a*(1-a) ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖z.1.1-p‖),
    mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖z.1.2‖),mul_nonneg ha.le (sq_nonneg ‖p‖)]

lemma packet_diag_bound (ha : 0 < a) (hb : a < 1) {z : PacketParam} (hz : ‖z‖ ≤ 1)
    (R : ℝ) (p : Momentum) : ‖packetDiagonal a R z p‖ ≤ (3+2/a)*shellWeight 1 R p := by
  unfold packetDiagonal
  by_cases hp : p ∈ annulus 1 R
  · have hh := packet_D_bound ha hb hz hp.1
    have hn : 0 ≤ packetD a z p := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity :
      0 ≤ (packetD a z p + 2/a*‖z.1.2‖)*(‖p‖^2*(shellWeight 1 R p)^2))]
    have hle : packetD a z p + 2/a*‖z.1.2‖ ≤ (3+2/a)*‖p‖ := by
      rw [add_mul]
      exact add_le_add hh (mul_le_mul_of_nonneg_left
        ((packet_param_bounds hz).2.1.trans hp.1) (by positivity))
    apply (mul_le_mul_of_nonneg_right hle (by positivity :
      0 ≤ ‖p‖^2*(shellWeight 1 R p)^2)).trans_eq
    rw [mul_assoc,shell_square]
  simp [shell_weight_off hp]

lemma packet_kinetic_lower (ha : 0 < a) (z : PacketParam) (x : Momentum × Momentum) :
    (1-a)*(‖x.1‖^2+‖x.2‖^2) ≤ packetE a z x := by
  rw [packetE,add_comm (‖x.1‖^2) (‖x.2‖^2)]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma packet_diagonal_continuous (ha : 0 < a) (hb : a < 1) (hR : 1 < R) :
    ContinuousAt (fun z => ∫ p, packetDiagonal a R z p) 0 := by
  have hi := (shell_weight_integral zero_lt_one hR).1.const_mul (3+2/a)
  apply continuousAt_of_dominated _ _ hi _
  · filter_upwards with z
    have := shell_weight_measurable 1 R
    apply Measurable.aestronglyMeasurable
    unfold packetDiagonal packetD; fun_prop
  · filter_upwards [Metric.closedBall_mem_nhds (0:PacketParam) zero_lt_one] with z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact Eventually.of_forall fun p => packet_diag_bound ha hb hz R p
  filter_upwards with p
  unfold packetDiagonal packetD
  fun_prop

lemma packet_gain_continuous (ha : 0 < a) (hb : a < 1) (hR : 1 < R) :
    Continuous (fun z => ∫ x, packetGain a R z x) := by
  have hi := (shell_weight_integral zero_lt_one hR).1
  rw [Measure.volume_eq_prod]
  apply continuous_of_dominated _ _ ((hi.mul_prod hi).const_mul (1/(2*(1-a)))) _
  · intro z
    have := shell_weight_measurable 1 R
    apply Measurable.aestronglyMeasurable
    unfold packetGain packetE; fun_prop
  · exact fun z => Eventually.of_forall fun x => gain_majorant (sub_pos.mpr hb) R
      x.1 x.2 (packet_kinetic_lower ha z x)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero] with x hx
  have hp := norm_pos_iff.mpr hx
  have h : ∀ z, packetE a z x ≠ 0 := fun z => ne_of_gt
    ((mul_pos (sub_pos.mpr hb) (by positivity)).trans_le (packet_kinetic_lower ha z x))
  unfold packetGain
  exact Continuous.div continuous_const (by unfold packetE; fun_prop) h

lemma packet_cost_continuous (ha : 0 < a) (hb : a < 1) (hR : 1 < R) :
    ContinuousAt (packetCost a R) 0 :=
  (packet_diagonal_continuous ha hb hR).sub
    (continuousAt_const.mul (packet_gain_continuous ha hb hR).continuousAt)

lemma packet_zero_diag (a R : ℝ) : packetDiagonal a R 0 = trimerDiagonal a R := by
  funext p
  simp only [packetDiagonal,trimerDiagonal,packetD,Prod.fst_zero,Prod.snd_zero,zero_sub,
    norm_neg,norm_zero,abs_zero,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [show a*(1-a)*‖p‖^2+(1-a)*‖p‖^2 = (1-a^2)*‖p‖^2 by ring,
    Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

lemma packet_zero_gain (a R : ℝ) : packetGain a R 0 = trimerGain a R := by
  funext x
  have he : packetE a 0 x = trimerKinetic a x.1 x.2 := by
    simp only [packetE,trimerKinetic,Prod.fst_zero,Prod.snd_zero,zero_sub,
      norm_zero,abs_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
    rw [show -x.1-x.2 = -(x.1+x.2) by abel,norm_neg,norm_add_sq_real]
    ring
  rw [packetGain,he,trimerGain]

theorem packet_negative {r : ℝ} (hr : 0 < r) (he : row r = 1)
    (ha : 0 < a) (hb : a < 1) (h : ratio r < a/(1-a)) :
    ∃ R ε μ : ℝ, 1 < R ∧ 0 < ε ∧ ε < 1 ∧ 0 < μ ∧
      ∀ y : Packet, ‖y‖ < ε → packetCost a R (y,μ) < 0 := by
  obtain ⟨R,hR,hT⟩ := supercritical_trimer hr he ha hb h
  have h₀ : packetCost a R 0 < 0 := by
    rw [packetCost,packet_zero_diag,packet_zero_gain]; exact hT
  have hf := (packet_cost_continuous ha hb hR).eventually_lt continuousAt_const h₀
  obtain ⟨δ,hδ,hf⟩ := Metric.eventually_nhds_iff.mp hf
  let ε := min (δ/2) (1/2)
  have hp : 0 < ε := by unfold ε; positivity
  have hq : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨R,ε,ε,hR,hp,(min_le_right _ _).trans_lt (by norm_num),hp,?_⟩
  intro y hy
  apply hf
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hp,max_lt_iff]
  exact ⟨hy.trans hq,hq⟩

end
end Stability
