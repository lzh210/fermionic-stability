import Stability.MomentumGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The product of two free resolvents in three dimensions. A zero
first parameter and the confluent case are both included. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 1000000
attribute [local fun_prop] Real.continuous_arctan

lemma momentum_ne_zero : ∀ᵐ z : Momentum, z ≠ 0 := by rw [ae_iff]; simp

lemma momentum_ball : volume.real (Metric.ball (0 : Momentum) 1) = π*4/3 := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]

theorem momentum_radial (f : ℝ → ℝ) :
    (∫ z : Momentum, f ‖z‖) = 4*π*∫ r in Ioi (0:ℝ), r^2*f r := by
  rw [integral_fun_norm_addHaar volume f, momentum_ball, finrank_euclideanSpace,
    Fintype.card_fin]
  norm_num [smul_eq_mul,nsmul_eq_mul]
  ring

def atanScale (a t : ℝ) := a*arctan (t/a)

lemma atan_scale_deriv (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (atanScale a) (a^2/(t^2+a^2)) t := by
  by_cases h : a = 0
  · unfold atanScale; simpa [h] using hasDerivAt_const t (0:ℝ)
  have hv := ((hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id' t).div_const a)).const_mul a
  unfold atanScale
  convert hv using 1
  norm_num
  field_simp
  ring

lemma atan_scale_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (atanScale a) atTop (𝓝 (a*(π/2))) := by
  rcases ha.eq_or_lt with h|h
  · unfold atanScale; simp [← h]
  exact ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_id.atTop_div_const h)).const_mul a

def resolventRadial (a b t : ℝ) := t^2/((t^2+a^2)*(t^2+b^2))

lemma resolvent_distinct {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    (∫ t in Ioi (0:ℝ), resolventRadial a b t) = π/(2*(a+b)) := by
  let g := fun t => (atanScale b t-atanScale a t)/(b^2-a^2)
  have hv : b^2-a^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hab.symm)
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivAt g (resolventRadial a b t) t := by
    have ht' : 0 < t := ht
    have hh := ((atan_scale_deriv b ht').sub (atan_scale_deriv a ht')).div_const (b^2-a^2)
    unfold g resolventRadial
    convert hh using 1
    field_simp
    ring
  have hl := ((atan_scale_limit hb.le).sub (atan_scale_limit ha)).div_const (b^2-a^2)
  have hc : ContinuousWithinAt g (Ici 0) 0 := by
    unfold g atanScale
    apply Continuous.continuousWithinAt
    simp only [div_eq_mul_inv]
    fun_prop
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg hc hd
    (fun _ _ => by unfold resolventRadial; positivity) hl
  rw [hi]
  simp only [g,atanScale,zero_div,arctan_zero,mul_zero,sub_self,sub_zero]
  field_simp
  ring

lemma resolvent_same {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0:ℝ), resolventRadial a a t) = π/(2*(a+a)) := by
  let g := fun t : ℝ => (arctan (t/a)/a - t/(t^2+a^2))/2
  have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) :
      HasDerivAt g (resolventRadial a a t) t := by
    have ht := hasDerivAt_id' t
    have atn := (hasDerivAt_arctan (t/a)).comp t (ht.div_const a)
    have h := ((atn.div_const a).sub (ht.div ((ht.pow 2).add_const (a^2))
      (by dsimp; positivity))).div_const 2
    unfold g resolventRadial
    convert h using 1
    norm_num
    field_simp
    ring
  have hv : Tendsto (fun t : ℝ => t/(t^2+a^2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h := hi.div (((hi.pow 2).const_mul (a^2)).const_add 1) (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp
    field_simp
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_id.atTop_div_const ha)
  have hl : Tendsto g atTop (𝓝 ((π/2/a-0)/2)) := ((ht.div_const a).sub hv).div_const 2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun _ _ => by unfold resolventRadial; positivity) hl]
  simp [g]
  field_simp
  ring

def resolventProduct (a b : ℝ) (z : Momentum) := 1/((‖z‖^2+a^2)*(‖z‖^2+b^2))

theorem resolvent_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Integrable (resolventProduct a b) ∧
    (∫ z, resolventProduct a b z) = 2*π^2/(a+b) := by
  have h : (∫ t in Ioi (0:ℝ), resolventRadial a b t) = π/(2*(a+b)) := by
    by_cases he : a = b
    · subst a; exact resolvent_same hb
    exact resolvent_distinct ha hb he
  have hv : (∫ z, resolventProduct a b z) = 2*π^2/(a+b) := by
    unfold resolventProduct
    rw [momentum_radial (fun t => 1/((t^2+a^2)*(t^2+b^2)))]
    simp only [← mul_div_assoc,mul_one]
    unfold resolventRadial at h
    rw [h]
    field_simp
    norm_num
  exact ⟨positive_integral_integrable (by rw [hv]; positivity),hv⟩

theorem resolvent_difference {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    let f := fun z : Momentum => 1/(‖z‖^2+a^2)-1/(‖z‖^2+b^2)
    Integrable f ∧ (∫ z, f z) = 2*π^2*(b-a) := by
  have hn := momentum_ne_zero
  have he : (fun z : Momentum => 1/(‖z‖^2+a^2)-1/(‖z‖^2+b^2)) =ᵐ[volume]
      fun z => (b^2-a^2)*resolventProduct a b z := by
    filter_upwards [hn] with z hz
    unfold resolventProduct
    field_simp
    ring
  obtain ⟨hi,hv⟩ := resolvent_integral ha hb
  refine ⟨(hi.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,hv]
  field_simp
  ring

end
end Stability

