import Stability.PhysicalClosure
import Stability.FormSubset

/-! Cauchy tests for the original energy and for its shifted positive square. All limits are in particle L² or in the scalar field. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {D : Type} [MeasureSpace D] {F : L D → ℝ → Prop}
    {b s : ℝ} {u : ℕ → L D} {x : L D}

/-- Equivalence of the explicit two-index epsilon criterion and convergence. -/
lemma two_index_zero (a : ℕ → ℕ → ℝ) :
    Tendsto (fun p : ℕ × ℕ => a p.1 p.2) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, |a n m| < ε := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq,sub_zero,eventually_atTop]
  constructor
  · intro h ε hp
    obtain ⟨⟨r,t⟩,hr⟩ := h ε hp
    exact ⟨max r t,fun n hn m hm => hr (n,m)
      ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hm⟩⟩
  intro h ε hp
  obtain ⟨r,hr⟩ := h ε hp
  exact ⟨(r,r),fun p h => hr p.1 h.1 p.2 h.2⟩

lemma audit_diff_norm (hu : CauchySeq u) :
    Tendsto (fun p : ℕ × ℕ => ‖u p.1-u p.2‖^2) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ × ℕ => ‖u p.1-u p.2‖) atTop (𝓝 0) := by
    rw [two_index_zero (fun n m => ‖u n-u m‖)]
    simp only [← dist_eq_norm,abs_of_nonneg dist_nonneg]
    exact Metric.cauchySeq_iff.mp hu
  simpa only [zero_pow (by decide : 2 ≠ 0)] using h.pow 2

lemma audit_differences (hb : 0 < b) (hu : CauchySeq u) (a : ℕ → ℕ → ℝ)
    (ha : ∀ n m d, F (u n-u m) d ↔ a n m=b*d+s*‖u n-u m‖^2) :
    differences F u ↔ Tendsto (fun p : ℕ × ℕ => a p.1 p.2) atTop (𝓝 0) := by
  let d := fun n m => (a n m-s*‖u n-u m‖^2)/b
  have hd (n m : ℕ) (e : ℝ) : F (u n-u m) e ↔ d n m=e := by
    unfold d
    rw [ha,div_eq_iff hb.ne']
    constructor <;> intro h <;> linarith
  have hf : differences F u ↔ Tendsto (fun p : ℕ × ℕ => d p.1 p.2) atTop (𝓝 0) := by
    rw [two_index_zero d]
    simp only [differences,hd,exists_eq_left']
  rw [hf]
  have ht := (audit_diff_norm hu).const_mul s
  constructor
  · intro h
    have he := (h.const_mul b).add ht
    rw [mul_zero,mul_zero,add_zero] at he
    apply he.congr
    intro p
    dsimp [d]
    rw [mul_div_cancel₀ _ hb.ne',sub_add_cancel]
  intro h
  have he := (h.sub ht).div_const b
  rw [mul_zero,sub_zero,zero_div] at he
  exact he

lemma audit_energy_cauchy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : FormCore H) {v : ℕ → H} (hv : ∀ n, v n ∈ q.domain) :
    EnergyCauchy q.value v ↔
      Tendsto (fun p : ℕ × ℕ => q.value (v p.1-v p.2)) atTop (𝓝 0) := by
  rw [two_index_zero (fun n m => q.value (v n-v m))]
  have h (n m : ℕ) : |q.value (v n-v m)| = q.value (v n-v m) :=
    abs_of_nonneg (core_nonneg q (q.domain.sub_mem (hv n) (hv m)))
  simp only [EnergyCauchy,h]

lemma audit_energy_limit {a c : ℕ → ℝ} {e : ℝ}
    (hb : 0 < b) (hu : Tendsto u atTop (𝓝 x))
    (ha : ∀ n, c n=b*a n+s*‖u n‖^2) :
    Tendsto a atTop (𝓝 e) ↔ Tendsto c atTop (𝓝 (b*e+s*‖x‖^2)) := by
  have ht := (hu.norm.pow 2).const_mul s
  constructor
  · intro h
    exact ((h.const_mul b).add ht).congr fun n => (ha n).symm
  intro h
  have he := (h.sub ht).div_const b
  rw [add_sub_cancel_right,mul_div_cancel_left₀ _ hb.ne'] at he
  exact he.congr fun n => by rw [ha,add_sub_cancel_right,mul_div_cancel_left₀ _ hb.ne']

end
end Stability

