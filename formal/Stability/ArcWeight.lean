import Stability.RectangleThreshold
import Stability.Trace

/-! The bounded angular factor in a normalized overlap. Its derivative
belongs to [-1,0] on the full physical interval. -/
open Real Set Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

def arcW (u : ℝ) := atanF (1/u^2-1)/u
def arcSlope (u : ℝ) := (u*arcW u-1)/(1-u^2)

variable {x u v : ℝ}

lemma atan_f_bounds (hx : 0 ≤ x) : 1/(1+x) ≤ atanF x ∧ atanF x ≤ 1 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hs := Real.sqrt_pos.mpr h
  rw [atanF,if_neg h.ne']
  constructor
  · rw [div_le_div_iff₀ (by positivity) hs]
    have h₁ := atan_lower hs.le
    rw [sq_sqrt hx] at h₁
    linarith [mul_nonneg hx (arctan_nonneg.mpr hs.le)]
  exact (div_le_one hs).mpr (atan_small hs.le)

lemma atan_f_deriv (hx : 0 < x) :
    HasDerivAt atanF ((1/(1+x)-atanF x)/(2*x)) x := by
  have hs := Real.sqrt_pos.mpr hx
  have h := Real.hasDerivAt_sqrt hx.ne'
  have hd := (h.arctan.div h hs.ne').congr_of_eventuallyEq
    (f₁:=atanF) (by
      filter_upwards [lt_mem_nhds hx] with t ht
      exact if_neg ht.ne')
  rw [atanF,if_neg hx.ne'] at *
  convert hd using 1
  rw [sq_sqrt hx.le]
  field_simp

@[simp] lemma arc_w_one : arcW 1 = 1 := by norm_num [arcW]

lemma arc_arg (hu : 0 < u) (hu' : u < 1) : 0 < 1/u^2-1 := by
  rw [sub_pos,one_lt_div (by positivity)]; nlinarith

lemma arc_w_range (hu : 0 < u) (hu' : u ≤ 1) : u ≤ arcW u ∧ arcW u ≤ 1/u := by
  rcases hu'.eq_or_lt with h|h
  · simp [h]
  obtain ⟨h₁,h₂⟩ := atan_f_bounds (arc_arg hu h).le
  rw [add_sub_cancel,one_div_div,div_one] at h₁
  refine ⟨?_,div_le_div_of_nonneg_right h₂ hu.le⟩
  exact (le_div_iff₀ hu).mpr ((sq u).ge.trans h₁)

lemma arc_w_deriv (hu : 0 < u) (hu' : u < 1) : HasDerivAt arcW (arcSlope u) u := by
  have hd := (((hasDerivAt_const u (1:ℝ)).div
    (hasDerivAt_pow 2 u) (by positivity)).sub_const 1)
  have h := ((atan_f_deriv (arc_arg hu hu')).comp u hd).div (hasDerivAt_id' u) hu.ne'
  have hx := arc_arg hu hu'
  have hp : 0 < 1-u^2 := by nlinarith
  unfold arcSlope arcW
  convert h using 1
  norm_num
  rw [one_div] at hx
  field_simp
  ring

lemma arc_slope_range (hu : 0 < u) (hu' : u < 1) :
    -1 ≤ arcSlope u ∧ arcSlope u ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := arc_w_range hu hu'.le
  have hp : 0 < 1-u^2 := by nlinarith
  rw [arcSlope,le_div_iff₀ hp,div_le_iff₀ hp]
  have h := (le_div_iff₀ hu).mp h₂
  constructor <;> nlinarith


lemma arc_w_continuous : ContinuousOn arcW (Ioc 0 1) := by
  intro x hx
  rcases hx.2.eq_or_lt with h|h
  · subst x
    unfold ContinuousWithinAt
    rw [arc_w_one]
    have hl : Tendsto id (nhdsWithin 1 (Ioc (0:ℝ) 1)) (nhds 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun y : ℝ => 1/y) (nhdsWithin 1 (Ioc 0 1)) (nhds 1) := by
      simpa only [div_one] using (tendsto_const_nhds (x:=(1:ℝ))).div hl one_ne_zero
    have hm : ∀ᶠ y : ℝ in nhdsWithin 1 (Ioc 0 1), y ∈ Ioc (0:ℝ) 1 := self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (hm.mono fun _ hy => (arc_w_range hy.1 hy.2).1)
      (hm.mono fun _ hy => (arc_w_range hy.1 hy.2).2)
  exact (arc_w_deriv hx.1 h).continuousAt.continuousWithinAt

lemma arc_w_lip_order (hu : 0 < u) (hv : v ≤ 1) (h : u < v) :
    |arcW v-arcW u| ≤ v-u := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope arcW arcSlope h
    (arc_w_continuous.mono (fun y hy => ⟨hu.trans_le hy.1,hy.2.trans hv⟩))
    (fun y hy => arc_w_deriv (hu.trans hy.1) (hy.2.trans_le hv))
  obtain ⟨h₁,h₂⟩ := arc_slope_range (hu.trans hx.1) (hx.2.trans_le hv)
  rw [he,le_div_iff₀ (sub_pos.mpr h)] at h₁
  rw [he,div_le_iff₀ (sub_pos.mpr h)] at h₂
  rw [abs_le]; constructor <;> linarith

theorem arc_w_lip (hu : u ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) :
    |arcW u-arcW v| ≤ |u-v| := by
  rcases lt_trichotomy u v with h|h|h
  · rw [abs_sub_comm,abs_sub_comm u,abs_of_pos (sub_pos.mpr h)]
    exact arc_w_lip_order hu.1 hv.2 h
  · simp [h]
  rw [abs_of_pos (sub_pos.mpr h)]
  exact arc_w_lip_order hv.1 hu.2 h

theorem arc_w_bounds (hu : u ∈ Ioc (0:ℝ) 1) : 0 < arcW u ∧ arcW u ≤ 2 := by
  refine ⟨hu.1.trans_le (arc_w_range hu.1 hu.2).1,?_⟩
  have hv := arc_w_lip hu (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  rw [arc_w_one,abs_of_nonpos (sub_nonpos.mpr hu.2),abs_le] at hv
  linarith [hu.1]

end
end Stability
