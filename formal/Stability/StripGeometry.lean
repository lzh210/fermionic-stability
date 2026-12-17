import Stability.CompactRadius
import Stability.SpatialBound

/-! Dimensionless data on a fixed rectangle. The total Jacobian
eliminates the norm of the nonzero pair center. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

structure StripPlan where
  d : ℝ
  e : ℝ
  ρ : ℝ
  S₀ : ℝ
  S₁ : ℝ
  T₀ : ℝ
  T₁ : ℝ

structure PlanPos (P : StripPlan) : Prop where
  d : 0 < P.d
  e : 0 ≤ P.e
  scale : 0 < P.ρ
  left : 0 < P.S₀
  right : 0 < P.T₀

def tangentSize (a b s : ℝ) := √(a^2*(1-s)^2+b^2*s^2)
def stripPrice (c : ℝ) (P : StripPlan) (s : ℝ) :=
  tangentPrice c P.d P.e (1-s) (tangentSize P.S₀ P.S₁ s) (tangentSize P.T₀ P.T₁ s)

def stripFactor (c ρ s : ℝ) :=
  (s^2+ρ^2*(1-s)^2)/(32*π^3*ρ*jacK c^2*jacU c^3*(1-s))
def vectorDensity (c : ℝ) (P : StripPlan) (s : ℝ) (h z : Momentum) :=
  stripFactor c P.ρ s * spatialSum (stripPrice c P s) c (1-s) s h z

structure StripData (c s u : ℝ) (h z : Momentum) : Prop where
  norm_h : ‖h‖ = jacB c*(1-s)
  norm_z : ‖z‖ = s
  dot : ⟪z,h⟫ = s*(jacB c*(1-s))*u

variable {c s m r R ρ : ℝ} {n k : Momentum}

lemma tangent_size_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (hs : s < 1) :
    0 < tangentSize a b s := by
  have hw := sub_pos.mpr hs
  unfold tangentSize
  positivity

lemma compact_pair (hm : 0 < m) (hl : 0 < jacRatio c) (hr : 0 < r)
    (hs : s = compactCoord m (jacRatio c) r) (hR : R = m+jacRatio c*r) :
    R*s = m ∧ R*(1-s) = jacRatio c*r := by
  have he : R*s = m := by
    rw [hs,compactCoord,← hR,mul_div_cancel₀ _ (by rw [hR]; positivity)]
  exact ⟨he,by rw [mul_sub,he,hR]; ring⟩

lemma compact_vectors (hc : 0 < c) (hc' : c < 1)
    (hR : 0 < R) (hs : 0 < s) (hw : R*(1-s) = jacRatio c*‖k‖)
    (hn : ‖n‖ = 1) (hk : k ≠ 0) :
    StripData c s (⟪n,k⟫/‖k‖) (((1+c)*R)⁻¹ • k) (s • n) := by
  have hl := jac_ratio_pos hc hc'
  have he : ((1+c)*R)⁻¹ * ‖k‖ = jacB c*(1-s) := by
    rw [jacB]; field_simp
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),he]
  · rw [norm_smul,Real.norm_of_nonneg hs.le,hn,mul_one]
  rw [real_inner_smul_left,real_inner_smul_right,← he]
  field_simp

lemma compact_factor (hc : 0 < c) (hc' : c < 1) (hm : 0 < m)
    (hr : 0 < r) (hρ : 0 < ρ)
    (hs : s = compactCoord m (jacRatio c) r) (hR : R = m+jacRatio c*r) :
    spatialFactor c ρ s (1-s)/R^3 = densityJac m (jacRatio c) r * stripFactor c ρ s := by
  have hj := jac_k_pos hc hc'
  have hl := jac_ratio_pos hc hc'
  have hRp : 0 < R := hR.symm ▸ (show 0 < m+jacRatio c*r by positivity)
  obtain ⟨h₁,h₂⟩ := compact_pair hm hl hr hs hR
  have hW := sub_pos.mpr (show s < 1 by rw [hs]; exact (compact_range hm hl hr).2)
  rw [spatialFactor,densityJac,stripFactor,← jac_cancellation hc hc',← hs,← hR]
  rw [show R^3=R*R^2 by ring]
  field_simp
  linear_combination -64*s*(R*(1-s)+jacRatio c*r)*h₂

end
end Stability
