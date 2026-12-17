import Stability.StripPole

/-! The two coincident and the two opposite-center contractions. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 670000

def diagonalTerm (L : LinearPrice) (c s u : ℝ) :=
  let m := stripM c s u
  let X := stripX c s u
  let A := stripA c s u
  let E := stripE c s u
  scalarPair L m m X 0 (4*X) 0 0 A E A E

def oppositeTerm (L : LinearPrice) (c s u : ℝ) :=
  scalarPair L (stripM c s u) (stripM c s (-u)) (c^2*(stripB c s^2-s^2))
    (4*c^2*s^2) (4*c^2*stripB c s^2)
    (4*jacK c^2*stripB c s^2*u^2) (4*jacK c^2*s^2*u^2)
    (stripA c s u) (stripE c s u) (stripA c s (-u)) (stripE c s (-u))

variable {c s u : ℝ} {h z : Momentum}

lemma strip_opposite_dot (g : StripData c s u h z) :
    ⟪spatialPole c h z,spatialPole c h (-z)⟫ = c^2*(stripB c s^2-s^2) := by
  simp only [spatialPole,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,inner_neg_right,real_inner_self_eq_norm_sq,
    real_inner_comm h z,g.norm_z,g.norm_h,stripB]
  ring

lemma strip_distances (g : StripData c s u h z) :
    ‖spatialPole c h z-spatialPole c h (-z)‖^2 = 4*c^2*s^2 ∧
    ‖spatialPole c h z- -spatialPole c h (-z)‖^2 = 4*c^2*stripB c s^2 := by
  simp only [norm_sub_sq_real,norm_neg,inner_neg_right,strip_opposite_dot g,strip_x g,
    strip_x (strip_neg g),stripX,stripZ]
  constructor <;> ring

lemma strip_slopes (g : StripData c s u h z) :
    MassSlope (spatialPole c h z) (spatialPole c h (-z)) (stripM c s u) (stripM c s (-u))
      (4*jacK c^2*stripB c s^2*u^2) ∧
    MassSlope (spatialPole c h z) (-spatialPole c h (-z)) (stripM c s u) (stripM c s (-u))
      (4*jacK c^2*s^2*u^2) := by
  obtain ⟨ha,hb⟩ := strip_distances g
  constructor <;>
    rw [MassSlope,mul_assoc _ (_-_ : ℝ),mul_comm (_-_) (_+_),← sq_sub_sq] <;>
    simp only [ha,hb,norm_neg,strip_x g,strip_x (strip_neg g),strip_m_sq g,
      strip_m_sq (strip_neg g),stripX,stripZ] <;> ring

lemma strip_double (g : StripData c s u h z) :
    ‖spatialPole c h z- -spatialPole c h z‖^2 = 4*stripX c s u := by
  rw [norm_sub_sq_real,norm_neg,inner_neg_right,real_inner_self_eq_norm_sq,strip_x g]
  ring

theorem strip_diagonal (L : LinearPrice) (hc : 0 < c) (hc' : c < 1)
    (hs : s < 1) (g : StripData c s u h z) :
    spatialI L c (1-s) h z z = 2*π^2*diagonalTerm L c s u := by
  have hm := strip_m_pos hc hc' hs g
  obtain ⟨ha,hb⟩ := slope_diagonal (spatialPole c h z) (stripM c s u)
  rw [spatialI,strip_m g,scalar_pair_identity L h hm hm ha hb,
    real_inner_self_eq_norm_sq,strip_x g,strip_a hc hc' g,strip_e hc hc' g,
    strip_double g,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),diagonalTerm]

theorem strip_opposite (L : LinearPrice) (hc : 0 < c) (hc' : c < 1)
    (hs : s < 1) (g : StripData c s u h z) :
    spatialI L c (1-s) h z (-z) = 2*π^2*oppositeTerm L c s u := by
  have gm := strip_neg g
  have hm := strip_m_pos hc hc' hs g
  have hn := strip_m_pos hc hc' hs gm
  obtain ⟨ha,hb⟩ := strip_slopes g
  rw [spatialI,strip_m g,strip_m gm,scalar_pair_identity L h hm hn ha hb,strip_opposite_dot g,
    (strip_distances g).1,(strip_distances g).2,strip_a hc hc' g,strip_e hc hc' g,
    strip_a hc hc' gm,strip_e hc hc' gm,oppositeTerm]

end
end Stability
