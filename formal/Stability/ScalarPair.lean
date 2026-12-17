import Stability.ScalarOverlap

/-! A normalized scalar expression for each of the three contractions. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 610000

def scalarPair (L : LinearPrice) (m n t D F v w A B E G : ℝ) :=
  2*(scalarLinear L m n t D v - scalarLinear L m n (-t) F w) +
    L.pole * ((scalarInverse m n D A E-scalarInverse m n F A G) -
      (scalarInverse m n F B E-scalarInverse m n D B G))

variable {m n v w : ℝ} {p q : Momentum}

lemma scalar_neg_identity (h p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    signedNeg h p q m n =
    2*π^2*((scalarInverse m n (‖p-q‖^2) (invScale (p+h) m) (invScale (q+h) n) -
      scalarInverse m n (‖p- -q‖^2) (invScale (p+h) m) (invScale (-q+h) n)) -
    (scalarInverse m n (‖p- -q‖^2) (invScale (-p+h) m) (invScale (q+h) n) -
      scalarInverse m n (‖p-q‖^2) (invScale (-p+h) m) (invScale (-q+h) n))) := by
  simp only [signedNeg,scalar_inverse_identity _ _ hm hn,add_sub_add_right_eq_sub,neg_sub_neg,
    show -p-q=-(p- -q) by module,norm_neg,norm_sub_rev q p]
  ring1

theorem scalar_pair_identity (L : LinearPrice) (h : Momentum)
    (hm : 0 < m) (hn : 0 < n) (hv : MassSlope p q m n v) (hw : MassSlope p (-q) m n w) :
    priceMoment L h p q m n =
    2*π^2*scalarPair L m n ⟪p,q⟫ (‖p-q‖^2) (‖p- -q‖^2) v w
      (invScale (p+h) m) (invScale (-p+h) m) (invScale (q+h) n) (invScale (-q+h) n) := by
  have h₁ := scalar_linear_identity L hm hn hv
  have h₂ := scalar_linear_identity L hm hn hw
  rw [inner_neg_right] at h₂
  rw [priceMoment,signed0,signed2,scalar_neg_identity h p q hm hn,scalarPair]
  linarith only [h₁,h₂]

lemma slope_diagonal (p : Momentum) (m : ℝ) :
    MassSlope p p m m 0 ∧ MassSlope p (-p) m m 0 := by simp [MassSlope]

lemma scalar_inverse_symm (m n D A E : ℝ) :
    scalarInverse m n D A E = scalarInverse n m D E A := by
  simp only [scalarInverse,add_comm m n,mul_comm A E,add_comm (m*E) (n*A)]

lemma scalar_pair_symm (L : LinearPrice) (m n t D F v w A B E G : ℝ) :
    scalarPair L m n t D F v w A B E G = scalarPair L n m t D F v w E G A B := by
  simp only [scalarPair,scalarLinear,scalar_inverse_symm n m]
  simp only [show n+m=m+n by ring,show n^2+m^2=m^2+n^2 by ring]
  ring1

end
end Stability
