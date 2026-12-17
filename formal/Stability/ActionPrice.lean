import Stability.ResponseFlip

/-! Two positive weighted square estimates suffice for the overlap.
The parameter e is one on the heavy channel and zero on the light channel. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 710000

def dualPrice (c d : ℝ) (p : Pair3) :=
  (1/internalOmega c p-1/homD c p)/(4*d)
def actionPrice (c d e : ℝ) (p : Pair3) :=
  dualPrice c d p + e*(34/25*(homD c p/lightOffset c p.1)-27/100/homD c p)
def actionDensity (c d e : ℝ) (f : Charge) (p : Pair3) :=
  actionPrice c d e p * ‖channelAction c (response c f) p‖^2
def ActionEstimate (c d e C : ℝ) : Prop :=
  ∀ f : Pair3 → ℂ, BaseCharge c f →
    Integrable (actionDensity c d e f) ∧
    (∫ p, actionDensity c d e f p) ≤ C * variance6 c f

def penaltyDensity (c : ℝ) (f : Charge) (p : Pair3) :=
  internalPenalty c p * ‖response c f p‖^2

variable {c b d : ℝ} {u v f : Pair3 → ℂ}

lemma omega_internal_bounds (hc : 0 < c) (hc' : c < 1) :
    ∀ᵐ p, 0 < internalOmega c p ∧ internalOmega c p < homD c p := by
  rw [← (preserving_pair_change c).map_eq,(pairChange c).measurableEmbedding.ae_map_iff]
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (center_omega_positive hc hc')] with p hp
  rcases p with ⟨S,x⟩
  change 0 < centerOmega c 0 S at hp
  have he : internalOmega c (pairChange c (S,x)) = centerOmega c 0 S := by
    change centerOmega c 0 (((pairChange c).symm (pairChange c (S,x))).1) = _
    rw [MeasurableEquiv.symm_apply_apply]
  rw [he,pair_change_D hc hc']
  exact ⟨hp,sub_pos.mp (pair_row_pos hp x)⟩

lemma dual_price_identity (hd : 0 < d) {p : Pair3}
    (h : 0 < internalOmega c p ∧ internalOmega c p < homD c p) :
    0 < d*internalPenalty c p ∧
      dualPrice c d p = 1/(4*(d*internalPenalty c p)) := by
  have ho := h.1
  have hD := ho.trans h.2
  have hh := sub_pos.mpr h.2
  unfold dualPrice internalPenalty
  constructor
  · positivity
  field_simp

lemma complex_young {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    ⟪z,w⟫ ≤ r*‖z‖^2 + 1/(4*r)*‖w‖^2 := by
  refine ((le_abs_self _).trans (abs_real_inner_le_norm z w)).trans ?_
  field_simp
  linarith only [sq_nonneg (2*r*‖z‖-‖w‖)]

lemma complex_double_young {r s : ℝ} (hr : 0 < r) (hs : r⁻¹ ≤ s) (z w : ℂ) :
    2*⟪z,w⟫ ≤ r*‖z‖^2 + s*‖w‖^2 := by
  have h := complex_young (show 0 < r/2 by positivity) z w
  rw [show 1/(4*(r/2))=r⁻¹/2 by field_simp; ring] at h
  linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖w‖)]

lemma single_self_point (hd : 0 < d) {p : Pair3}
    (h : 0 < internalOmega c p ∧ internalOmega c p < homD c p) (z w : ℂ) :
    ⟪z,w⟫ ≤ d*(internalPenalty c p * ‖z‖^2) + dualPrice c d p * ‖w‖^2 := by
  obtain ⟨hp,he⟩ := dual_price_identity hd h
  rw [he,← mul_assoc]
  exact complex_young hp _ _

lemma price_swapped (b d : ℝ) (p : Pair3) :
    actionPrice (1-b) d 1 p.swap = dualPrice b d p + heavyInverse b p := by
  have he : lightOffset (1-b) p.swap.1 = heavyD b*‖p.2‖^2 := by
    simp only [lightOffset,heavyD,Prod.swap,show 1+(1-b) = 2-b by ring]
    ring
  rw [actionPrice,one_mul,dualPrice,dualPrice,omega_flip,homD_flip,he,heavyInverse]

lemma density_swap (b d : ℝ) (f : Charge) (p : Pair3) :
    actionDensity (1-b) d 1 (f ∘ Prod.swap) p.swap =
      (dualPrice b d p + heavyInverse b p) *
      ‖channelAction (1-b) (response b f ∘ Prod.swap) p.swap‖^2 := by
  rw [actionDensity,response_swap,price_swapped]

end
end Stability
