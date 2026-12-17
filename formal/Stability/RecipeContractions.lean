import Stability.RecipeData

/-! The diagonal entries use the exact coincident-pole value.
The off-diagonal entry retains four different inverse-square terms. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 850000

variable {f : ℝ → ℝ} {m n D F X a b c s u : ℝ}

lemma recipe_linear_eq (hf : ArcAgreement f) (L : LinearPrice)
    (hm : 0 < m) (hn : 0 < n) (hd : 0 ≤ D) (t v : ℝ) :
    recipeLinear (realRecipe f) (toRecipePrice L) m n t D v = scalarLinear L m n t D v := by
  simp only [recipeLinear,recipe_real_mul,recipe_real_add,recipe_real_sub,recipe_real_num,
    recipe_real_div,recipe_real_sq,Int.cast_one,Int.cast_ofNat,toRecipePrice]
  rw [recipe_ordinary hf (add_pos hm hn) hd,scalarLinear]
  ring

lemma recipe_diagonal_entry (hf : ArcAgreement f) (L : LinearPrice) (d : ℝ)
    (hm : 0 < m) (hx : 0 ≤ X) (ha : 0 < a) (hb : 0 < b)
    (hd : InverseData m m (4*X) a b) :
    recipeDiagonal (realRecipe f) (toRecipePrice L) ⟨d,m,X,a,b⟩ =
      scalarPair L m m X 0 (4*X) 0 0 a b a b := by
  have hz : recipeAngle (realRecipe f) (m*b+m*a) (a*b*(4*X+(m+m)^2)) =
      scalarInverse m m (4*X) a b := recipe_angle_agrees hf hd.1 hd.2
  simp only [recipeDiagonal,recipe_real_mul,recipe_real_add,recipe_real_sub,recipe_real_num,
    recipe_real_div,recipe_real_sq,recipe_real_inv,Int.cast_one,Int.cast_ofNat,div_one,toRecipePrice]
  rw [hz,recipe_ordinary hf (add_pos hm hm) (by positivity : 0 ≤ 4*X),scalarPair,
    inverse_coincident hm ha,inverse_coincident hm hb,scalar_inverse_symm _ _ _ b a]
  simp only [scalarLinear,zero_div,atan_f_zero]
  ring

lemma recipe_diagonal_eq (hf : ArcAgreement f) (L : LinearPrice) (g : StripPhysical c s u) :
    recipeDiagonal (realRecipe f) (toRecipePrice L) (poleData c s u) = diagonalTerm L c s u := by
  obtain ⟨hx,ha,hb,hd⟩ := physical_diagonal g
  exact recipe_diagonal_entry hf L _ (physical_mass g) hx ha hb hd

lemma recipe_cross_eq (hf : ArcAgreement f) (L : LinearPrice) (g : StripPhysical c s u) :
    recipeCross (realRecipe f) (toRecipePrice L) (poleData c s u) (poleData c s (-u))
      c (jacK c) s (stripB c s) u = oppositeTerm L c s u := by
  have hm := physical_mass g
  have hn := physical_mass (physical_neg g)
  have hd : 0 ≤ 4*c^2*s^2 := by positivity
  have he : 0 ≤ 4*c^2*stripB c s^2 := by positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := physical_cross g
  simp only [recipeCross,recipe_real_mul,recipe_real_add,recipe_real_sub,recipe_real_num,
    recipe_real_sq,Int.cast_one,Int.cast_ofNat,Int.cast_zero,div_one,zero_sub,poleData]
  rw [recipe_linear_eq hf L hm hn hd,recipe_linear_eq hf L hm hn he,
    recipe_inverse_agrees hf h₁,recipe_inverse_agrees hf h₂,recipe_inverse_agrees hf h₃,
    recipe_inverse_agrees hf h₄,oppositeTerm,scalarPair]
  rfl

theorem recipe_core_eq (hf : ArcAgreement f) (P : StripPlan) (g : StripPhysical c s u) :
    recipeCore (realRecipe f) (toRecipePlan P) π c (jacK c) (jacU c) (jacV c)
      s (stripB c s) u = rectWeight c P.ρ s * rectNumerator (stripPrice c P s) c s u := by
  simp only [recipeCore,recipe_price_eq,recipe_side_eq,recipe_gram_eq,recipe_real_mul,
    recipe_real_sub,recipe_real_num,recipe_real_add,Int.cast_zero,Int.cast_one,Int.cast_ofNat,
    div_one,zero_sub,recipe_weight_eq,recipe_diagonal_eq hf _ g,recipe_diagonal_eq hf _
      (physical_neg g),recipe_cross_eq hf _ g]
  rfl

theorem recipe_numerator (hf : ArcAgreement f) (heavy : Bool) (g : StripPhysical c s u) :
    recipeTop (realRecipe f) heavy π c s u =
      rectWeight c (physicalPlan heavy).ρ s *
      rectNumerator (stripPrice c (physicalPlan heavy) s) c s u := by
  rw [recipe_top_eq,recipe_core_eq hf _ g]

theorem recipe_endpoint (hf : ArcAgreement f) (heavy : Bool) (g : StripPhysical c 1 u) :
    recipeTop (realRecipe f) heavy π c 1 u = 0 := by
  rw [recipe_numerator hf heavy g,numerator_limit,mul_zero]

theorem recipe_rectangle_eq (hf : ArcAgreement f) (heavy : Bool) (g : StripPhysical c s u) :
    recipeFull (realRecipe f) heavy π c s u = rectangleDensity c (physicalPlan heavy) (s,u) := by
  simp only [recipeFull,recipe_numerator hf heavy g,recipe_real_div,
    recipe_real_num,recipe_real_sub,Int.cast_one,div_one,rectangleDensity]

end
end Stability
