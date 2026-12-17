import Stability.SlopeJet

/-! Exact checks for the radial endpoint. The bound is on the
Lipschitz constant of the numerator, before dividing by 1-s. -/
namespace Stability
set_option maxHeartbeats 120000000
set_option maxRecDepth 32000
set_option Elab.async false

def slopeCap (h : Bool) : ℤ := if h then 549 else 1

def slopeTest (h : Bool) := (slopeResult h).value.ok &&
  decide ((slopeResult h).rate ≤ slopeCap h*jetScale)

theorem heavy_slope_test : slopeTest true = true := by decide +kernel
theorem light_slope_test : slopeTest false = true := by decide +kernel

lemma slope_test_valid (h : Bool) :
    (slopeResult h).value.ok = true ∧ (slopeResult h).rate ≤ slopeCap h*jetScale := by
  have he : slopeTest h = true := by cases h; exact light_slope_test; exact heavy_slope_test
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
  exact ⟨ha,of_decide_eq_true hb⟩

end Stability
