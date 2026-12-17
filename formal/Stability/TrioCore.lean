import Stability.CDFComparison
import Stability.DataQuadratic

/-! Algebra on the trimer domain and truncation to compact momentum
support. This step uses absolute integrability, with no mass restriction. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

variable {u v : Momentum → ℂ}

lemma trio_initial_zero : TrioInitial 0 := ⟨measurable_zero,by simp⟩

lemma trio_initial_add (hu : TrioInitial u) (hv : TrioInitial v) : TrioInitial (u+v) :=
  ⟨hu.1.add hv.1,weighted_add (by fun_prop) (fun _ => sqrt_nonneg _) hu.1 hv.1 hu.2 hv.2⟩

lemma trio_initial_sub (hu : TrioInitial u) (hv : TrioInitial v) : TrioInitial (u-v) :=
  ⟨hu.1.sub hv.1,weighted_sub (by fun_prop) (fun _ => sqrt_nonneg _) hu.1 hv.1 hu.2 hv.2⟩

lemma trio_cross_line (K : Pair3 → ℝ) (u v : Vector3) (t : ℝ) (p : Pair3) :
    mixedPair K (u+(t:ℂ) • v) (u+(t:ℂ) • v) p = (1-t)*mixedPair K u u p +
      t*mixedPair K (u+v) (u+v) p + (t^2-t)*mixedPair K v v p := by
  simp only [mixedPair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem trio_T_line (P : LabPoint) (hu : TrioInitial u) (hv : TrioInitial v) (t : ℝ) :
    trioT P.a P.μ (u+(t:ℂ) • v) = (1-t)*trioT P.a P.μ u + t*trioT P.a P.μ (u+v) +
      (t^2-t)*trioT P.a P.μ v := by
  have hd := weighted_line (w:=singleD P.a P.μ) (by unfold singleD; fun_prop)
    (fun _ => sqrt_nonneg _) hu.1 hv.1 (trio_diag_integrable P.pos P.small P.shift.le hu)
      (trio_diag_integrable P.pos P.small P.shift.le hv) t
  have hh := integrate_line (D:=mixedPair (physicalSingle P.a P.μ) (u+(t:ℂ) • v) (u+(t:ℂ) • v))
    (t:=t) (trio_physical_rep P hu).1 (trio_physical_rep P (trio_initial_add hu hv)).1
    (trio_physical_rep P hv).1 (trio_cross_line _ u v t)
  unfold trioT singleCost
  rw [(trio_physical_rep P (trio_initial_add hu (trio_initial_cmul _ hv))).2,
    (trio_physical_rep P hu).2,(trio_physical_rep P hv).2,
    (trio_physical_rep P (trio_initial_add hu hv)).2,hd,hh]
  ring

lemma trio_T_parallelogram (P : LabPoint) (hu : TrioInitial u) (hv : TrioInitial v) :
    trioT P.a P.μ (u+v) + trioT P.a P.μ (u-v) = 2*(trioT P.a P.μ u+trioT P.a P.μ v) := by
  have hh := trio_T_line P hu hv (-1)
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,← sub_eq_add_neg] at hh
  linarith only [hh]

def trioCut (u : Vector3) (n : ℕ) := (Metric.ball (0:Momentum) n).indicator u
def trioTail (u : Vector3) (n : ℕ) := u - trioCut u n
def TrioBounded (R : ℝ) (u : Vector3) : Prop := ∀ x, u x ≠ 0 → ‖x‖ < R

lemma trio_cut_initial (hu : TrioInitial u) (n : ℕ) : TrioInitial (trioCut u n) := by
  refine ⟨hu.1.indicator measurableSet_ball,?_⟩
  apply (hu.2.indicator (measurableSet_ball (x:=(0:Momentum)) (ε:=(n:ℝ)))).congr
  filter_upwards with x
  by_cases h : x ∈ Metric.ball (0:Momentum) n <;> simp [trioCut,Set.indicator,h]

lemma trio_cut_bounded (u : Vector3) (n : ℕ) : TrioBounded n (trioCut u n) := by
  intro x hx
  by_contra hn
  exact hx (Set.indicator_of_notMem (by simpa only [Metric.mem_ball,dist_zero_right] using hn :
    x ∉ Metric.ball (0:Momentum) n) _)

lemma trio_tail_either (u : Vector3) (n : ℕ) (x : Momentum) :
    trioTail u n x = 0 ∨ trioTail u n x = u x := by
  by_cases h : x ∈ Metric.ball (0:Momentum) n <;> simp [trioTail,trioCut,Set.indicator,h]

lemma trio_tail_eventual (u : Vector3) (x : Momentum) : ∀ᶠ n in atTop, trioTail u n x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : ‖x‖ < n := hN.trans_le (by exact_mod_cast hn)
  simp [trioTail,trioCut,Metric.mem_ball,hh]

theorem trio_cut_dense (P : LabPoint) (hu : TrioInitial u) :
    Tendsto (fun n => trioT P.a P.μ (u-trioCut u n)) atTop (𝓝 0) := by
  have hi (n : ℕ) : TrioInitial (trioTail u n) := trio_initial_sub hu (trio_cut_initial hu _)
  have hd : Tendsto (fun n => singleCost (singleD P.a P.μ) (trioTail u n)) atTop (𝓝 0) := by
    apply integral_tail_zero (trio_diag_integrable P.pos P.small P.shift.le hu)
      (fun n => trio_diag_integrable P.pos P.small P.shift.le (hi n))
    · intro n x
      rcases trio_tail_either u n x with h|h <;> simp [h]
    intro x
    filter_upwards [trio_tail_eventual u x] with n h
    simp [h]
  have he : Tendsto (fun n => physicalValue P.a P.μ (trioTail u n)) atTop (𝓝 0) := by
    simp_rw [fun n => (trio_physical_rep P (hi n)).2]
    apply integral_tail_zero (trio_physical_rep P hu).1 (fun n => (trio_physical_rep P (hi n)).1)
    · intro n p
      rcases trio_tail_either u n p.1 with h|h <;>
        rcases trio_tail_either u n p.2 with k|k <;> simp [mixedPair,h,k]
    intro p
    filter_upwards [trio_tail_eventual u p.1] with n h
    simp [mixedPair,h]
  exact (add_zero (0:ℝ) ▸ hd.add he : Tendsto _ _ (𝓝 (0:ℝ)))

end
end Stability

