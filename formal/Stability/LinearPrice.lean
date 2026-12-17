import Stability.ScaleIntensity

/-! A spatial majorant in the span of the constant, square radius
and translated inverse square. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

structure LinearPrice where
  flat : ℝ
  quad : ℝ
  pole : ℝ

def priceAt (L : LinearPrice) (h x : Momentum) :=
  L.flat + L.quad*‖x‖^2 + L.pole*invSquare (x+h)

def linearPrice (P N Q w S T : ℝ) : LinearPrice :=
  let a := (P+N/S^2)/(2*S)
  ⟨P*S/2-3*N/(2*S)+Q/(2*T)+w^2*a, a, Q*T/2⟩

def tangentPrice (c d e w S T : ℝ) :=
  linearPrice (34/25*e) (w^2*(1/(4*d)+27/100*e)) (w^2/(4*d*jacV c)) w S T

lemma positive_tangent {S : ℝ} (hs : 0 < S) (X : ℝ) : X ≤ (S+X^2/S)/2 := by
  field_simp
  linarith only [sq_nonneg (S-X)]

lemma negative_tangent {S X : ℝ} (hs : 0 < S) (hx : 0 < X) :
    3/(2*S)-X^2/(2*S^3) ≤ 1/X := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg (X-S)) (show 0 ≤ X+2*S by positivity)]

lemma singular_tangent {T Y : ℝ} (ht : 0 < T) (hy : 0 ≤ Y) :
    1/Y ≤ (1/T+T*(1/Y^2))/2 := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,div_zero,zero_pow (by decide : 2 ≠ 0),div_zero]
    positivity
  field_simp
  linarith only [sq_nonneg (T-Y)]

lemma linear_price_bound {P N Q w S T : ℝ}
    (hp : 0 ≤ P) (hn : 0 ≤ N) (hq : 0 ≤ Q) (hw : 0 < w)
    (hs : 0 < S) (ht : 0 < T) (h x : Momentum) :
    P*spatialD w x - N*(1/spatialD w x) + Q*(1/‖x+h‖) ≤
      priceAt (linearPrice P N Q w S T) h x := by
  have h₁ := mul_le_mul_of_nonneg_left (positive_tangent hs (spatialD w x)) hp
  have h₂ := mul_le_mul_of_nonneg_left (negative_tangent hs (spatial_d_pos hw x)) hn
  have h₃ := mul_le_mul_of_nonneg_left (singular_tangent ht (norm_nonneg (x+h))) hq
  rw [spatial_d_sq] at h₁ h₂
  simp only [priceAt,linearPrice,invSquare]
  refine (add_le_add (sub_le_sub h₁ h₂) h₃).trans (le_of_eq ?_)
  ring

lemma price_rescale (d e K R V w X Y : ℝ) (hK : 0 < K) (hR : 0 < R) (hw : 0 < w) :
    (1/(K*R*V*Y)-1/(K*R*X))/(4*d)+e*(34/25*(K*R*X/((K*R)^2*w^2))-27/100/(K*R*X)) =
    ((34/25*e)*X-(w^2*(1/(4*d)+27/100*e))*(1/X)+(w^2/(4*d*V))*(1/Y))/(K*R*w^2) := by
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  field_simp
  ring

theorem spatial_price_upper {c d e R w S T : ℝ} {k h : Momentum}
    (hS : SliceScale c R w k h) (hd : 0 < d) (he : 0 ≤ e)
    (hs : 0 < S) (ht : 0 < T) (x : Momentum) :
    actionPrice c d e (k,spatialP c R k x) ≤
      priceAt (tangentPrice c d e w S T) h x/(jacK c*R*w^2) := by
  have hj := jac_k_pos hS.pos hS.small
  have hv := jac_v_pos hS.pos hS.small
  have hw := hS.width
  have hr := hS.radius
  simp only [actionPrice,dualPrice,spatial_omega hS,spatial_diagonal hS,hS.offset]
  rw [price_rescale _ _ _ _ _ _ _ _ hj hr hw]
  exact div_le_div_of_nonneg_right (linear_price_bound (by positivity) (by positivity)
    (by positivity) hw hs ht h x) (by positivity)

end
end Stability
