import Stability.StripPhysical

/-! Matching the mass and price parameters of the integer integrand
to those of the real rectangle formula. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 670000

def physicalPlan (heavy : Bool) := if heavy then heavyPlan else lightPlan
def physicalMass (heavy : Bool) (α : ℝ) := if heavy then 1-1/(1+α) else 1/(1+α)

def toRecipePlan (P : StripPlan) : RecipePlan ℝ :=
  ⟨P.d,P.e,P.ρ,P.S₀,P.S₁,P.T₀,P.T₁⟩
def toRecipePrice (L : LinearPrice) : RecipePrice ℝ := ⟨L.flat,L.quad,L.pole⟩
def poleData (c s u : ℝ) : RecipeSide ℝ :=
  ⟨stripD c s u,stripM c s u,stripX c s u,stripA c s u,stripE c s u⟩

lemma recipe_plan_eq (f : ℝ → ℝ) (heavy : Bool) :
    recipePlan (realRecipe f) heavy = toRecipePlan (physicalPlan heavy) := by
  cases heavy <;> norm_num [recipePlan,physicalPlan,toRecipePlan,heavyPlan,lightPlan,realRecipe]

lemma recipe_size_eq (f : ℝ → ℝ) (s a b : ℝ) :
    recipeSize (realRecipe f) s a b = tangentSize a b s := by
  simp only [recipeSize,recipe_real_root,recipe_real_add,recipe_real_mul,recipe_real_sub,
    recipe_real_sq,recipe_real_num,Int.cast_one,div_one,tangentSize]

lemma recipe_price_eq (f : ℝ → ℝ) (P : StripPlan) (c s : ℝ) :
    recipePrice (realRecipe f) (toRecipePlan P) s (jacV c) =
      toRecipePrice (stripPrice c P s) := by
  simp only [recipePrice,recipe_size_eq,recipe_real_add,recipe_real_sub,recipe_real_mul,
    recipe_real_inv,recipe_real_sq,recipe_real_num,recipe_real_div,Int.cast_one,Int.cast_ofNat,
    div_one,toRecipePlan,toRecipePrice,stripPrice,tangentPrice,linearPrice]
  congr 1 <;> ring

lemma recipe_side_eq (f : ℝ → ℝ) (c s u : ℝ) :
    recipeSide (realRecipe f) c (jacK c) s (stripB c s) u = poleData c s u := by
  simp only [recipeSide,recipe_real_add,recipe_real_sub,recipe_real_mul,
    recipe_real_sq,recipe_real_num,recipe_real_root,Int.cast_one,Int.cast_ofNat,
    div_one,poleData,stripD,stripM,stripX,stripA,stripE,stripZ,mul_assoc]

lemma recipe_gram_eq (f : ℝ → ℝ) (V s x y : ℝ) :
    recipeGram (realRecipe f) V s x y = gramCoef V s x y := by
  simp only [recipeGram,recipe_real_div,recipe_real_mul,recipe_real_add,recipe_real_sq,
    recipe_real_inv,recipe_real_num,recipe_real_sub,Int.cast_ofNat,Int.cast_one,div_one,gramCoef]

lemma recipe_weight_eq (f : ℝ → ℝ) (c ρ s : ℝ) :
    recipeWeight (realRecipe f) π ρ (jacK c) (jacU c) s = rectWeight c ρ s := by
  simp only [recipeWeight,recipe_real_div,recipe_real_mul,recipe_real_add,recipe_real_sq,
    recipe_real_num,recipe_real_sub,Int.cast_ofNat,Int.cast_one,div_one,rectWeight,
    show jacU c * jacU c^2 = jacU c^3 by ring]

lemma recipe_top_eq (f : ℝ → ℝ) (heavy : Bool) (c s u : ℝ) :
    recipeTop (realRecipe f) heavy π c s u =
      recipeCore (realRecipe f) (toRecipePlan (physicalPlan heavy)) π c
        (jacK c) (jacU c) (jacV c) s (stripB c s) u := by
  simp only [recipeTop,recipe_plan_eq,recipe_real_div,recipe_real_mul,recipe_real_add,
    recipe_real_sq,recipe_real_sub,recipe_real_inv,recipe_real_root,recipe_real_num,
    Int.cast_ofNat,Int.cast_one,div_one,jacK,jacU,jacV,stripB,jacB,jacRatio]

end
end Stability
