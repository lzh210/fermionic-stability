import Stability.PropagatorDiff

/-! A scalar truncation preserves the cancellation of two translates
uniformly in the cutoff. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def truncateAt (N : ℕ) (x : ℝ) := min (max x (-(N:ℝ))) N
def clipped (N : ℕ) (a x : Momentum) := truncateAt N ⟪a,x⟫
def shiftedClip (N : ℕ) (a p q : Momentum) (z : ℝ × Momentum) :=
  (clipped N a (z.2+mixPoint p q z.1) - clipped N a (z.2-mixPoint p q z.1))/2

lemma truncate_bound (N : ℕ) (x : ℝ) : |truncateAt N x| ≤ N := by
  rw [abs_le,truncateAt]
  exact ⟨le_min (le_max_right _ _) (by linarith [(Nat.cast_nonneg (α:=ℝ) N)]),min_le_right _ _⟩

lemma truncate_lipschitz (N : ℕ) (x y : ℝ) :
    |truncateAt N x-truncateAt N y| ≤ |x-y| := by
  unfold truncateAt
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le (abs_max_sub_max_le_abs _ _ _) (by simp)

lemma truncate_abs (N : ℕ) (x : ℝ) : |truncateAt N x| ≤ |x| := by
  have he : truncateAt N 0 = 0 := by unfold truncateAt; simp
  simpa only [he,sub_zero] using truncate_lipschitz N x 0

lemma truncate_eventual (x : ℝ) : ∀ᶠ N in atTop, truncateAt N x = x := by
  obtain ⟨M,hM⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop M] with N hN
  obtain ⟨hl,hr⟩ := abs_le.mp (hM.le.trans (Nat.cast_le.mpr hN))
  exact (congrArg (fun t : ℝ => min t (N:ℝ)) (max_eq_left hl)).trans (min_eq_left hr)

lemma clip_meas (N : ℕ) (a : Momentum) : Measurable (clipped N a) := by
  unfold clipped truncateAt; fun_prop

lemma clip_bound (N : ℕ) (a : Momentum) : ∃ C, ∀ x, ‖clipped N a x‖ ≤ C :=
  ⟨N,fun _ => by rw [Real.norm_eq_abs]; exact truncate_bound _ _⟩

lemma shifted_clip_bound (N : ℕ) (a p q : Momentum) {z : ℝ × Momentum}
    (hz : z.1 ∈ Icc (0:ℝ) 1) :
    |shiftedClip N a p q z| ≤ |⟪a,p⟫| + |⟪a,q⟫| := by
  rw [shiftedClip,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_div_of_nonneg_right (truncate_lipschitz N _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [inner_add_right,inner_sub_right,show ∀ x y : ℝ, x+y-(x-y)=2*y by intros; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [mixPoint,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hz.1,abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hz.2)
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hz.1))

lemma shifted_clip_eventual (a p q : Momentum) (z : ℝ × Momentum) :
    ∀ᶠ N in atTop, shiftedClip N a p q z = ⟪a,mixPoint p q z.1⟫ := by
  filter_upwards [truncate_eventual ⟪a,z.2+mixPoint p q z.1⟫,
    truncate_eventual ⟪a,z.2-mixPoint p q z.1⟫] with N h₁ h₂
  rw [shiftedClip,clipped,clipped,h₁,h₂,inner_add_right,inner_sub_right]
  ring

variable {m n : ℝ}

lemma clipped_moment_limit (a p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun N => ∫ x, clipped N a x * propOdd p q m n x) atTop
      (𝓝 (∫ x, ⟪a,x⟫ * propOdd p q m n x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖⟪a,x⟫ * propOdd p q m n x‖) _
    (odd_direction_integrable a p q hm hn).norm
  · intro N
    filter_upwards with x
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (truncate_abs N _) (norm_nonneg _)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [truncate_eventual ⟪a,x⟫] with N hN
    rw [clipped,hN]
  intro N
  apply Measurable.aestronglyMeasurable
  have := clip_meas N a
  unfold propOdd propProd propagator propDen; fun_prop

end
end Stability
