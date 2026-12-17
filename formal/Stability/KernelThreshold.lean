import Stability.KernelReduction

/-! Two scalar bounds on explicit nonnegative functions suffice.
The center scales can be chosen independently. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section

theorem kernel_threshold {α r s : ℝ} (h : CriticalRatio α) (hr : 0 < r) (hs : 0 < s)
    (hH : KernelEstimate (1-1/(1+α)) (47/200) 1 r (594/1000))
    (hL : KernelEstimate (1/(1+α)) (31/1000) 0 s (33/1000)) (P : LabPoint) (ν : ℝ) :
    (Stable P ν ↔ P.a/(1-P.a) ∈ Icc (1/α) α) ∧
    (P.a/(1-P.a) ∈ Icc (1/α) α → BoundAt P ν (-2500*(max 0 (-ν))^2)) := by
  have ha := h.1
  have hb : 0 < 1/(1+α) := by positivity
  have hc : 1/(1+α) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact action_threshold h
    (action_of_kernel (sub_pos.mpr hc) (sub_lt_self 1 hb) (by norm_num) (by norm_num) hr hH)
    (action_of_kernel hb hc (by norm_num) le_rfl hs hL) P ν

end
end Stability
