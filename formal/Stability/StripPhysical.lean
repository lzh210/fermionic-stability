import Stability.RealRecipe

/-! Every point of the closed integration rectangle is realized by
two Euclidean vectors. This includes collinearity and the limiting face. -/
open Real Set
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

structure StripPhysical (c s u : ℝ) : Prop where
  pos : 0 < c
  small : c < 1
  left : 0 ≤ s
  right : s ≤ 1
  cosine : |u| ≤ 1

variable {c s u : ℝ}

lemma physical_neg (g : StripPhysical c s u) : StripPhysical c s (-u) :=
  ⟨g.pos,g.small,g.left,g.right,(abs_neg _).le.trans g.cosine⟩

lemma axis_cosine (hu : |u| ≤ 1) :
    ∃ n : Momentum, ‖n‖ = 1 ∧ ⟪axis,n⟫ = u := by
  let n : Momentum := EuclideanSpace.single 0 u + EuclideanSpace.single 1 (√(1-u^2))
  have hz : 0 ≤ 1-u^2 := sub_nonneg.mpr (by simpa using
    (sq_le_sq.mpr (hu.trans (abs_one (α:=ℝ)).ge)))
  refine ⟨n,?_,?_⟩
  · have he : ‖n‖^2 = 1 := by
      simp [n,norm_add_sq_real,EuclideanSpace.inner_single_left,Real.norm_eq_abs,
        sq_abs,sq_sqrt hz]
    nlinarith [norm_nonneg n]
  simp [axis,n,EuclideanSpace.inner_single_left]

theorem strip_physical_data (g : StripPhysical c s u) :
    ∃ h z, StripData c s u h z := by
  obtain ⟨n,hn,he⟩ := axis_cosine g.cosine
  have hb := mul_nonneg (jac_b_pos g.pos g.small).le (sub_nonneg.mpr g.right)
  refine ⟨(jacB c*(1-s)) • n,s • axis,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hb,hn,mul_one]
  · rw [norm_smul,Real.norm_of_nonneg g.left]
    simp [axis]
  rw [real_inner_smul_left,real_inner_smul_right,he,← mul_assoc s]

lemma physical_mass (g : StripPhysical c s u) : 0 < stripM c s u := by
  rcases g.right.eq_or_lt with he|he
  · simpa [he,stripM,stripD,stripB,stripZ] using jac_k_pos g.pos g.small
  obtain ⟨h,z,hd⟩ := strip_physical_data g
  exact strip_m_pos g.pos g.small he hd

lemma inverse_shifted (h p q : Momentum) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    InverseData m n (‖p-q‖^2) (invScale (p+h) m) (invScale (q+h) n) := by
  simpa only [add_sub_add_right_eq_sub] using inverse_data (p+h) (q+h) hm hn

lemma physical_diagonal (g : StripPhysical c s u) :
    0 ≤ stripX c s u ∧ 0 < stripA c s u ∧ 0 < stripE c s u ∧
    InverseData (stripM c s u) (stripM c s u) (4*stripX c s u) (stripA c s u) (stripE c s u) := by
  obtain ⟨h,z,t⟩ := strip_physical_data g
  have hm := physical_mass g
  rw [← strip_a g.pos g.small t,← strip_e g.pos g.small t,← strip_double t]
  exact ⟨(strip_x t).symm ▸ sq_nonneg _,inv_scale_pos _ hm,inv_scale_pos _ hm,
    inverse_shifted _ _ _ hm hm⟩

def CrossData (m n D F a b e f : ℝ) := InverseData m n D a e ∧
  InverseData m n F a f ∧ InverseData m n F b e ∧ InverseData m n D b f

lemma physical_cross (g : StripPhysical c s u) :
    CrossData (stripM c s u) (stripM c s (-u)) (4*c^2*s^2) (4*c^2*stripB c s^2)
      (stripA c s u) (stripE c s u) (stripA c s (-u)) (stripE c s (-u)) := by
  obtain ⟨h,z,t⟩ := strip_physical_data g
  have hm := physical_mass g
  have hn := physical_mass (physical_neg g)
  let p := spatialPole c h z
  let q := spatialPole c h (-z)
  have he : ‖-p-q‖ = ‖p- -q‖ := by rw [show -p-q=-(p- -q) by module,norm_neg]
  have hf : ‖-p- -q‖ = ‖p-q‖ := by rw [neg_sub_neg,norm_sub_rev]
  rw [← strip_a g.pos g.small t,← strip_e g.pos g.small t,
    ← strip_a g.pos g.small (strip_neg t),← strip_e g.pos g.small (strip_neg t),
    ← (strip_distances t).1,← (strip_distances t).2]
  refine ⟨inverse_shifted h p q hm hn,inverse_shifted h p (-q) hm hn,?_,?_⟩
  · simpa only [he] using inverse_shifted h (-p) q hm hn
  simpa only [hf] using inverse_shifted h (-p) (-q) hm hn

end
end Stability
