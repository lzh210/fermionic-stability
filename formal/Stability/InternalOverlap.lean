import Stability.SingleQuadratic

/-! A single variational estimate on the explicitly constructed pair
output suffices for the full stability interval. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 520000

def InternalOverlap (b : ℝ) : Prop :=
  ∀ (f v : Pair3 → ℂ), BaseCharge b f → BaseCharge b v →
    adverseSingle b (response b f+v) - cost6 (homD b) v ≤ (24/25)^2 * variance6 b f

theorem separation_of_overlap {b : ℝ} (hb : 0 < b) (ha : b < 1)
    (ov : InternalOverlap b) : Separation b := by
  intro f hf
  have hh := response_base hb ha hf
  have hg := base_sub hf hh
  refine ⟨_,_,hg,hh,Eventually.of_forall (fun p => sub_add_cancel (f p) _),?_⟩
  have hq := ov f _ hf (base_smul (24/25) hg)
  rw [adverse_quadratic hb ha hh hg,add_sub_cancel,cost6_smul] at hq
  unfold singleDefect
  linarith only [hq,adverse_nonnegative hb ha hh,response_gap_le_variance hb ha hf,
    response_norm hb ha hf]

theorem overlap_threshold {α : ℝ} (h : CriticalRatio α)
    (ov : InternalOverlap (1/(1+α))) (P : LabPoint) (ν : ℝ) :
    (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
    (P.a/(1-P.a) ∈ Icc (1/α) α → BoundAt P ν (-2500*(max 0 (-ν))^2)) := by
  have hp := h.1
  exact separation_threshold h (separation_of_overlap (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) ov) P ν

end
end Stability
