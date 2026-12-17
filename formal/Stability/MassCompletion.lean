import Stability.ChargeClosable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Passage between the integral convention for squared norms and the
complete space of L² equivalence classes. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

variable {X : Type*} [MeasureSpace X]

abbrev SquareSpace (X : Type*) [MeasureSpace X] := Lp ℂ 2 (volume : Measure X)

lemma class_sq (f : SquareSpace X) : ‖f‖^2 = massNorm (fun x => f x) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,massNorm]

lemma to_class_sq {f : X → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = massNorm f :=
  (class_sq _).trans (norm_congr_ae hf.coeFn_toLp)

lemma to_class_dist {f g : X → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = massNorm (f-g) := by
  rw [dist_eq_norm,← MemLp.toLp_sub]
  exact to_class_sq _

lemma class_integrable (f : SquareSpace X) : Integrable (fun x => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)

lemma mass_mem {f : X → ℂ} (hm : Measurable f) (hf : Integrable (fun x => ‖f x‖^2)) :
    MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hf

lemma mass_limit {f : ℕ → X → ℂ} {g : X → ℂ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) ↔
      Tendsto (fun n => massNorm (f n-g)) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [fun n => (to_class_dist (hf n) hg).symm]
  constructor
  · intro h
    simpa using h.pow 2
  intro h
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using h.sqrt

theorem mass_complete {f : ℕ → X → ℂ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (fun x => ‖f n x‖^2))
    (hc : EnergyCauchy massNorm f) :
    ∃ g : X → ℂ, Measurable g ∧ Integrable (fun x => ‖g x‖^2) ∧
      Tendsto (fun n => massNorm (f n-g)) atTop (𝓝 0) := by
  let hf := fun n => mass_mem (hm n) (hi n)
  let F := fun n => (hf n).toLp (f n)
  have hh : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc (ε^2) (by positivity)
    refine ⟨N,fun n hn m hk => ?_⟩
    have hd : dist (F n) (F m)^2 < ε^2 :=
      (to_class_dist (hf n) (hf m)).trans_lt (hN n hn m hk)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hh
  refine ⟨fun x => g x,(Lp.stronglyMeasurable g).measurable,class_integrable g,?_⟩
  apply (mass_limit hf (Lp.memLp g)).mp
  simpa [F] using hg

lemma mass_add_le {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable (fun x => ‖f x‖^2))
    (hj : Integrable (fun x => ‖g x‖^2)) :
    massNorm (f+g) ≤ 2*(massNorm f + massNorm g) := by
  linarith only [mass_parallelogram hf hg hi hj,mass_norm_nonneg (f-g)]

lemma mass_sub_le {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hi : Integrable (fun x => ‖f x‖^2))
    (hj : Integrable (fun x => ‖g x‖^2)) :
    massNorm (f-g) ≤ 2*(massNorm f + massNorm g) := by
  linarith only [mass_parallelogram hf hg hi hj,mass_norm_nonneg (f+g)]

lemma mass_sub_comm (f g : X → ℂ) : massNorm (f-g) = massNorm (g-f) := by
  simp only [massNorm,Pi.sub_apply,norm_sub_rev (f _) (g _)]

lemma mass_add_zero {f g : ℕ → X → ℂ}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hi : ∀ n, Integrable (fun x => ‖f n x‖^2)) (hj : ∀ n, Integrable (fun x => ‖g n x‖^2))
    (hl : Tendsto (fun n => massNorm (f n)) atTop (𝓝 0))
    (hk : Tendsto (fun n => massNorm (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => massNorm (f n+g n)) atTop (𝓝 0) := by
  have ht := (hl.add hk).const_mul 2
  rw [add_zero,mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => mass_norm_nonneg _) (fun n => mass_add_le (hf n) (hg n) (hi n) (hj n))

lemma energy_cauchy_bound {E : Type*} [Sub E] {Q W : E → ℝ} {w : ℕ → E} {a : ℝ}
    (ha : 0 < a) (hb : ∀ n m, a*Q (w n-w m) ≤ W (w n-w m)) (hc : EnergyCauchy W w) :
    EnergyCauchy Q w := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc (a*ε) (mul_pos ha hε)
  exact ⟨N,fun n hn m hm => lt_of_mul_lt_mul_left
    ((hb n m).trans_lt (hN n hn m hm)) ha.le⟩

end
end Stability
