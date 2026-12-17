import Stability.ScalarPair

/-! All scalar data for one of the two poles. Changing the sign of
the pair center amounts to reversing the polar cosine. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 630000

def stripB (c s : ℝ) := jacB c*(1-s)
def stripZ (c s u : ℝ) := s^2+stripB c s^2-2*s*stripB c s*u
def stripD (c s u : ℝ) := √((1-s)^2+stripZ c s u)
def stripM (c s u : ℝ) := jacK c * stripD c s u
def stripX (c s u : ℝ) := c^2 * stripZ c s u
def stripA (c s u : ℝ) := s^2+jacK c^2*(1-s)^2+2*(1-c)*(stripB c s^2-s*stripB c s*u)
def stripE (c s u : ℝ) := s^2+jacK c^2*(1-s)^2+2*(1+c)*(stripB c s^2-s*stripB c s*u)

variable {c s u : ℝ} {h z : Momentum}

lemma strip_neg (g : StripData c s u h z) : StripData c s (-u) h (-z) := by
  refine ⟨g.norm_h,(norm_neg z).trans g.norm_z,?_⟩
  rw [inner_neg_left,g.dot,mul_neg]

lemma strip_z (g : StripData c s u h z) : ‖z-h‖^2 = stripZ c s u := by
  rw [norm_sub_sq_real,g.norm_z,g.norm_h,g.dot,stripZ,stripB]
  ring

lemma strip_d (g : StripData c s u h z) : spatialD (1-s) (z-h) = stripD c s u := by
  rw [spatialD,strip_z g,stripD]

lemma strip_m (g : StripData c s u h z) : spatialWidth c (1-s) h z = stripM c s u := by
  rw [spatialWidth,strip_d g,stripM]

lemma strip_x (g : StripData c s u h z) : ‖spatialPole c h z‖^2 = stripX c s u := by
  rw [spatialPole,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,strip_z g,stripX]

lemma strip_m_sq (g : StripData c s u h z) :
    stripM c s u^2 = jacK c^2*((1-s)^2+stripZ c s u) := by
  rw [← strip_m g,spatialWidth,mul_pow,spatial_d_sq,strip_z g]

lemma strip_h_dot (g : StripData c s u h z) :
    ⟪spatialPole c h z,h⟫ = c*(s*stripB c s*u-stripB c s^2) := by
  rw [spatialPole,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,
    g.norm_h,g.dot,stripB]

lemma strip_a (hc : 0 < c) (hc' : c < 1) (g : StripData c s u h z) :
    invScale (spatialPole c h z+h) (stripM c s u) = stripA c s u := by
  rw [invScale,norm_add_sq_real,strip_x g,g.norm_h,strip_h_dot g,strip_m_sq g,stripA,
    stripX,stripZ,stripB,jac_k_sq hc hc']
  ring

lemma strip_e (hc : 0 < c) (hc' : c < 1) (g : StripData c s u h z) :
    invScale (-spatialPole c h z+h) (stripM c s u) = stripE c s u := by
  rw [invScale,norm_add_sq_real,norm_neg,inner_neg_left,strip_x g,g.norm_h,
    strip_h_dot g,strip_m_sq g,stripE,stripX,stripZ,stripB,jac_k_sq hc hc']
  ring

lemma strip_m_pos (hc : 0 < c) (hc' : c < 1) (hs : s < 1) (g : StripData c s u h z) :
    0 < stripM c s u := by
  rw [← strip_m g]
  exact spatial_width_pos hc hc' (sub_pos.mpr hs) h z

end
end Stability
