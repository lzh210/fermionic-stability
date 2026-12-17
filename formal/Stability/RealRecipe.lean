import Stability.JetAngle
import Stability.RecipeTransfer

/-! Recovering a scalar overlap from the bounded angular function.
Both the identity and the enclosure use the same arithmetic expression. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

def realRecipe (f : ℝ → ℝ) : Recipe ℝ where
  num a b := (a:ℝ)/b
  add := (·+·)
  sub := (·-·)
  mul := (·*·)
  inv := (·⁻¹)
  root := Real.sqrt
  arc := f

def ArcAgreement (f : ℝ → ℝ) := ∀ u ∈ Ioc (0:ℝ) 1, f u = arcW u

lemma interior_agrees : ArcAgreement interiorArc := fun _ hu => if_pos hu

lemma jet_relation {x y : ℝ} (p : LocalPoint x y) :
    RecipeRel jetRecipe (realRecipe interiorArc) (Covers x y) :=
  ⟨cover_num x y,cover_add,cover_sub,cover_mul p,cover_inverse p,cover_root p,cover_arc p⟩

variable {f : ℝ → ℝ} {t Y m n D a b : ℝ}

lemma recipe_real_num (f : ℝ → ℝ) (a b : ℤ) : (realRecipe f).num a b = (a:ℝ)/b := rfl
lemma recipe_real_add (f : ℝ → ℝ) (x y : ℝ) : (realRecipe f).add x y = x+y := rfl
lemma recipe_real_mul (f : ℝ → ℝ) (x y : ℝ) : (realRecipe f).mul x y = x*y := rfl
lemma recipe_real_sub (f : ℝ → ℝ) (x y : ℝ) : (realRecipe f).sub x y = x-y := rfl
lemma recipe_real_inv (f : ℝ → ℝ) (x : ℝ) : (realRecipe f).inv x = 1/x := (one_div x).symm
lemma recipe_real_root (f : ℝ → ℝ) (x : ℝ) : (realRecipe f).root x = √x := rfl

lemma recipe_real_sq (f : ℝ → ℝ) (x : ℝ) : recipeSq (realRecipe f) x = x^2 := (sq x).symm
lemma recipe_real_div (f : ℝ → ℝ) (x y : ℝ) :
    recipeDiv (realRecipe f) x y = x/y := (div_eq_mul_inv x y).symm

lemma recipe_angle_agrees (hf : ArcAgreement f) (ht : 0 < t) (hy : t^2 ≤ Y) :
    recipeAngle (realRecipe f) t Y = atanF (Y/t^2-1)/t := by
  have hp : 0 < Y := (sq_pos_of_pos ht).trans_le hy
  have hr := sqrt_pos.mpr hp
  have he : t*(√Y)⁻¹ ∈ Ioc (0:ℝ) 1 := by
    rw [← div_eq_mul_inv]
    exact ⟨by positivity,(div_le_one hr).mpr ((Real.le_sqrt ht.le hp.le).mpr hy)⟩
  change (√Y)⁻¹ * f (t*(√Y)⁻¹) = _
  rw [hf _ he,arcW,show 1/(t*(√Y)⁻¹)^2=Y/t^2 by rw [mul_pow,inv_pow,sq_sqrt hp.le]; field_simp]
  field_simp

lemma recipe_ordinary (hf : ArcAgreement f) (ht : 0 < t) (hd : 0 ≤ D) :
    recipeAngle (realRecipe f) t (D+t^2) = atanF (D/t^2)/t := by
  rw [recipe_angle_agrees hf ht (le_add_of_nonneg_left hd),add_div,div_self (by positivity),
    add_sub_cancel_right]

def InverseData (m n D a b : ℝ) :=
  0 < m*b+n*a ∧ (m*b+n*a)^2 ≤ a*b*(D+(m+n)^2)

lemma inverse_data (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    InverseData m n (‖p-q‖^2) (invScale p m) (invScale q n) := by
  have ha := inv_scale_pos p hm
  have hb := inv_scale_pos q hn
  refine ⟨by positivity,?_⟩
  have hz : 0 ≤ ‖invPole p m-invPole q n‖^2/(invWidth p m+invWidth q n)^2 := by positivity
  rw [kelvin_ratio p q hm hn,sub_nonneg,le_div_iff₀ (by positivity),one_mul] at hz
  exact hz

lemma recipe_inverse_agrees (hf : ArcAgreement f) (hd : InverseData m n D a b) :
    recipeInverse (realRecipe f) m n D a b = scalarInverse m n D a b := by
  simp only [recipeInverse,recipe_real_mul,recipe_real_add,recipe_real_sq,
    recipe_angle_agrees hf hd.1 hd.2,scalarInverse]

lemma inverse_coincident (hm : 0 < m) (ha : 0 < a) :
    scalarInverse m m 0 a a = 1/((m+m)*a) := by
  have h : a*a*(0+(m+m)^2)/(m*a+m*a)^2-1 = 0 := by field_simp; ring
  simp only [scalarInverse,h,atan_f_zero,add_mul]

end
end Stability
