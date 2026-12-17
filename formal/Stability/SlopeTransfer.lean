import Stability.SlopeNonlinear
import Stability.SlopeChecks

/-! Evaluate at (s,u) and (1,u) with a common mass fraction.
The slope estimate propagates along exactly the same calculation
as the quartic bound. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def pairedRecipe {A : Type} (o : Recipe A) : Recipe (A × A) where
  num i j := (o.num i j,o.num i j)
  add x y := (o.add x.1 y.1,o.add x.2 y.2)
  sub x y := (o.sub x.1 y.1,o.sub x.2 y.2)
  mul x y := (o.mul x.1 y.1,o.mul x.2 y.2)
  inv x := (o.inv x.1,o.inv x.2)
  root x := (o.root x.1,o.root x.2)
  arc x := (o.arc x.1,o.arc x.2)

lemma pair_relation_left {A : Type} (o : Recipe A) :
    RecipeRel (pairedRecipe o) o (fun a b => a.1 = b) := by
  constructor <;> intros <;> subst_vars <;> rfl

lemma pair_relation_right {A : Type} (o : Recipe A) :
    RecipeRel (pairedRecipe o) o (fun a b => a.2 = b) := by
  constructor <;> intros <;> subst_vars <;> rfl

lemma paired_top (o : Recipe ℝ) (b : Bool) (p c s u : ℝ) :
    recipeTop (pairedRecipe o) b (p,p) (c,c) (s,1) (u,u) =
    (recipeTop o b p c s u,recipeTop o b p c 1 u) := by
  apply Prod.ext
  · exact rel_top (pair_relation_left o) b rfl rfl rfl rfl
  exact rel_top (pair_relation_right o) b rfl rfl rfl rfl

variable {s u α w : ℝ}

lemma slope_relation (hw : 0 ≤ w) :
    RecipeRel slopeRecipe (pairedRecipe (realRecipe upperArc)) (SlopeCovers w) :=
  ⟨fun i j hj => slope_constant w (cover_num 0 0 i j hj),slope_cover_add,slope_cover_sub,
    slope_cover_mul hw,slope_cover_inverse hw,slope_cover_root hw,slope_cover_arc⟩

lemma slope_cover_s (hs : s ∈ Ioo gridCut 1) : SlopeCovers (1-s) slopeS (s,1) := by
  have he := hs.1
  rw [grid_cut_eq] at he
  have hd := hs.2
  refine ⟨?_,?_,?_⟩
  · apply cover_interval 0 0 (by decide) <;> push_cast <;> linarith
  · apply cover_interval 0 0 (by decide) <;> norm_num
  intro _
  change |(s-1)*jetScale| ≤ (jetScale:ℝ)*(1-s)
  rw [abs_mul,abs_of_pos jet_scale_real,abs_of_neg (sub_neg.mpr hd)]
  exact le_of_eq (by ring)

lemma slope_cover_u (hu : |u| ≤ 1) (w : ℝ) : SlopeCovers w slopeU (u,u) := by
  apply slope_constant
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  apply cover_interval 0 0 (by decide) <;> norm_num <;> assumption

lemma slope_covered (b : Bool) (h : CriticalRatio α) (hs : s ∈ Ioo gridCut 1)
    (hu : |u| ≤ 1) :
    SlopeCovers (1-s) (slopeResult b)
      (recipeTop (realRecipe upperArc) b π (physicalMass b α) s u,
       recipeTop (realRecipe upperArc) b π (physicalMass b α) 1 u) := by
  rw [← paired_top]
  exact rel_top (slope_relation (sub_nonneg.mpr hs.2.le)) b
    (slope_constant _ (pi_jet 0 0)) (slope_constant _ (mass_jet h b 0 0))
    (slope_cover_s hs) (slope_cover_u hu _)

theorem endpoint_pointwise (b : Bool) (h : CriticalRatio α) (hs : s ∈ Ioo gridCut 1)
    (hu : |u| ≤ 1) : gridDensity α b (s,u) ≤ (slopeCap b : ℝ) := by
  have h₁ := slope_covered b h hs hu
  obtain ⟨ho,hc⟩ := slope_test_valid b
  have h₂ := h₁.rate ho
  obtain ⟨hp,hq⟩ := physical_mass_range h b
  have hg : StripPhysical (physicalMass b α) s u :=
    ⟨hp,hq,(grid_cut_range.1.trans hs.1).le,hs.2.le,hu⟩
  have ht : StripPhysical (physicalMass b α) 1 u := ⟨hp,hq,zero_le_one,le_rfl,hu⟩
  have hd := sub_pos.mpr hs.2
  dsimp only at h₂
  rw [recipe_endpoint upper_agrees b ht,sub_zero] at h₂
  have hb : ((slopeResult b).rate:ℝ) ≤ (slopeCap b:ℝ)*jetScale := by exact_mod_cast hc
  rw [gridDensity,← recipe_rectangle_eq upper_agrees b hg,recipeFull,
    recipe_real_div,recipe_real_sub,recipe_real_num,Int.cast_one,div_one,div_le_iff₀ hd]
  apply le_of_mul_le_mul_right _ jet_scale_real
  rw [mul_right_comm (slopeCap b:ℝ)]
  exact (le_abs_self _).trans (h₂.trans (mul_le_mul_of_nonneg_right hb hd.le))

end
end Stability
