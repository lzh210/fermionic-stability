import Stability.TrioTest

/-! Closability of the trimer charge form from below. No relative
bound strictly below one is used. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 680000

variable {u v : Momentum → ℂ} {R : ℝ}

lemma trio_diag_test_diff (P : LabPoint) (hu : TrioInitial u) (hv : TrioInitial v)
    (hr : TrioBounded R v) :
    singleCost (singleD P.a P.μ) (u-v) =
      singleCost (singleD P.a P.μ) u + singleCost (singleD P.a P.μ) v -
        2 * ∫ x, trioDiagTest P u v x := by
  have hi := trio_diag_integrable P.pos P.small P.shift.le hu
  have hj := trio_diag_integrable P.pos P.small P.shift.le hv
  have ht := (trio_diag_test_bound P hu hv hr).1
  unfold singleCost
  rw [← integral_add' hi hj,← integral_const_mul,← integral_sub (hi.add hj) (ht.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [trioDiagTest,Pi.sub_apply,Pi.add_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  ring

lemma trio_cross_test_diff (P : LabPoint) (hu : TrioInitial u) (hv : TrioInitial v)
    (hr : TrioBounded R v) :
    physicalValue P.a P.μ (u-v) = physicalValue P.a P.μ u + physicalValue P.a P.μ v -
      2 * ∫ p, trioCrossTest P u v p := by
  have ht := (trio_cross_test_bound P hu hv hr).1
  obtain ⟨hi,he⟩ := trio_physical_rep P hu
  obtain ⟨hj,hf⟩ := trio_physical_rep P hv
  have hg : Integrable (fun p : Pair3 => trioCrossTest P u v p + trioCrossTest P u v p.swap) :=
    ht.add ht.swap
  have hs : 2*(∫ p, trioCrossTest P u v p) =
      ∫ p : Pair3, trioCrossTest P u v p + trioCrossTest P u v p.swap := by
    have ht' : Integrable (fun p : Pair3 => trioCrossTest P u v p.swap) := ht.swap
    have he' : (∫ p : Pair3, trioCrossTest P u v p.swap) = ∫ p, trioCrossTest P u v p :=
      integral_prod_swap (trioCrossTest P u v)
    rw [integral_add ht ht',he',two_mul]
  rw [(trio_physical_rep P (trio_initial_sub hu hv)).2,he,hf,hs,← integral_add' hi hj,
    ← integral_sub (hi.add hj) hg]
  apply integral_congr_ae
  filter_upwards with p
  simp only [trioCrossTest,mixedPair,physical_single_formula,trio_energy_swap,Pi.sub_apply,Pi.add_apply,
    Prod.fst_swap,Prod.snd_swap,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
    Complex.sub_im]
  ring

theorem trio_test_diff (P : LabPoint) (hu : TrioInitial u) (hv : TrioInitial v)
    (hr : TrioBounded R v) :
    trioT P.a P.μ (u-v) = trioT P.a P.μ u + trioT P.a P.μ v - 2*trioTest P u v := by
  unfold trioT trioTest
  rw [trio_diag_test_diff P hu hv hr,trio_cross_test_diff P hu hv hr]
  ring

def TrioChargeClosable (P : LabPoint) : Prop :=
  ∀ w : ℕ → Momentum → ℂ, (∀ n, TrioInitial (w n)) →
    Tendsto (fun n => massNorm (w n)) atTop (𝓝 0) →
    EnergyCauchy (trioT P.a P.μ) w → Tendsto (fun n => trioT P.a P.μ (w n)) atTop (𝓝 0)

theorem trio_charge_closable_of_positive {P : LabPoint}
    (hp : ∀ u, TrioInitial u → 0 ≤ trioT P.a P.μ u) : TrioChargeClosable P := by
  intro w hw hl hc
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (hp _ (hw n)),?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/8) (by positivity)
  obtain ⟨j,hj⟩ := ((trio_cut_dense P (hw N)).eventually
    (gt_mem_nhds (show 0 < ε/8 by positivity))).exists
  let v := trioCut (w N) j
  have hv : TrioInitial v := trio_cut_initial (hw N) _
  have hr : TrioBounded j v := trio_cut_bounded _ _
  have ht := trio_test_limit P hw hv hr hl
  filter_upwards [eventually_ge_atTop N,
    ht.eventually (gt_mem_nhds (show 0 < ε/8 by positivity))] with n hn hm
  have hx := trio_initial_sub (hw n) (hw N)
  have hy := trio_initial_sub (hw N) hv
  have he := trio_T_parallelogram P hx hy
  rw [sub_add_sub_cancel,trio_test_diff P (hw n) hv hr] at he
  have hj' : trioT P.a P.μ (w N-v) < ε/8 := hj
  have hm' : trioTest P (w n) v < ε/8 := hm
  linarith only [he,hp _ hv,hp _ (trio_initial_sub hx hy),hN n hn N le_rfl,hj',hm',hε]

lemma trio_control {P : LabPoint} {ν : ℝ} (h : TrioStable P ν) (hu : TrioInitial u) :
    √P.μ/8 * massNorm u ≤ trioT P.a P.μ u := by
  obtain ⟨α,ha,_⟩ := critical_ratio_unique
  exact trio_charge_lower ha P.pos P.small ((trio_threshold ha P ν).1.mp h) P.shift hu

lemma trio_positive {P : LabPoint} {ν : ℝ} (h : TrioStable P ν) (hu : TrioInitial u) :
    0 ≤ trioT P.a P.μ u :=
  (mul_nonneg (by positivity) (mass_norm_nonneg _)).trans (trio_control h hu)

theorem trio_charge_closable {P : LabPoint} {ν : ℝ} (h : TrioStable P ν) : TrioChargeClosable P :=
  trio_charge_closable_of_positive (fun _ hu => trio_positive h hu)

end
end Stability

