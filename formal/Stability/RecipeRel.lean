import Stability.Recipe
import Mathlib.Tactic

/-! A logical relation for the straight-line calculation. It can be
instantiated with pointwise enclosures or with two-point estimates. -/
namespace Stability
set_option maxHeartbeats 840000

variable {A B : Type}

structure RecipeRel (o : Recipe A) (p : Recipe B) (R : A → B → Prop) : Prop where
  num : ∀ i j, 0 < j → R (o.num i j) (p.num i j)
  add : ∀ {a b x y}, R a x → R b y → R (o.add a b) (p.add x y)
  sub : ∀ {a b x y}, R a x → R b y → R (o.sub a b) (p.sub x y)
  mul : ∀ {a b x y}, R a x → R b y → R (o.mul a b) (p.mul x y)
  inv : ∀ {a x}, R a x → R (o.inv a) (p.inv x)
  root : ∀ {a x}, R a x → R (o.root a) (p.root x)
  arc : ∀ {a x}, R a x → R (o.arc a) (p.arc x)

structure PlanRel (R : A → B → Prop) (P : RecipePlan A) (Q : RecipePlan B) : Prop where
  d : R P.d Q.d
  e : R P.e Q.e
  scale : R P.ρ Q.ρ
  S₀ : R P.S₀ Q.S₀
  S₁ : R P.S₁ Q.S₁
  T₀ : R P.T₀ Q.T₀
  T₁ : R P.T₁ Q.T₁

structure PriceRel (R : A → B → Prop) (L : RecipePrice A) (M : RecipePrice B) : Prop where
  flat : R L.flat M.flat
  quad : R L.quad M.quad
  pole : R L.pole M.pole

structure SideRel (R : A → B → Prop) (X : RecipeSide A) (Y : RecipeSide B) : Prop where
  D : R X.D Y.D
  m : R X.m Y.m
  square : R X.X Y.X
  a : R X.a Y.a
  e : R X.e Y.e

variable {o : Recipe A} {p : Recipe B} {R : A → B → Prop} (h : RecipeRel o p R)
include h

lemma rel_sq {x x'} (hx : R x x') : R (recipeSq o x) (recipeSq p x') :=
  h.mul hx hx

lemma rel_div {x x' y y'} (hx : R x x') (hy : R y y') :
    R (recipeDiv o x y) (recipeDiv p x' y') :=
  h.mul hx (h.inv hy)

lemma rel_angle {t t' Y Y'} (ht : R t t') (hy : R Y Y') :
    R (recipeAngle o t Y) (recipeAngle p t' Y') :=
  h.mul (h.inv (h.root hy)) (h.arc (h.mul ht (h.inv (h.root hy))))

lemma rel_size {s s' a a' b b'} (hs : R s s') (ha : R a a') (hb : R b b') :
    R (recipeSize o s a b) (recipeSize p s' a' b') :=
  h.root (h.add (h.mul (rel_sq h ha) (rel_sq h (h.sub (h.num 1 1 (by decide)) hs)))
    (h.mul (rel_sq h hb) (rel_sq h hs)))

lemma rel_plan (heavy : Bool) : PlanRel R (recipePlan o heavy) (recipePlan p heavy) := by
  cases heavy <;> simp only [recipePlan,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> apply h.num <;> decide

lemma rel_price {P Q s s' V V'} (hp : PlanRel R P Q) (hs : R s s') (hv : R V V') :
    PriceRel R (recipePrice o P s V) (recipePrice p Q s' V') := by
  obtain ⟨_,_,_,_,_,_,_⟩ := hp
  dsimp only [recipePrice]
  constructor <;> dsimp only
  all_goals
    repeat' first | assumption | apply h.num; decide | apply h.add | apply h.sub | apply h.mul |
      apply h.inv | apply rel_div h | apply rel_sq h | apply rel_size h

lemma rel_side {c c' K K' s s' b b' u u'}
    (hc : R c c') (hk : R K K') (hs : R s s') (hb : R b b') (hu : R u u') :
    SideRel R (recipeSide o c K s b u) (recipeSide p c' K' s' b' u') := by
  dsimp only [recipeSide]
  constructor <;> dsimp only
  all_goals
    repeat' first | assumption | apply h.num; decide | apply h.add | apply h.sub | apply h.mul |
      apply h.root

lemma rel_gram {V V' s s' x x' y y'}
    (hv : R V V') (hs : R s s') (hx : R x x') (hy : R y y') :
    R (recipeGram o V s x y) (recipeGram p V' s' x' y') := by
  unfold recipeGram
  repeat' first | assumption | apply h.num; decide | apply h.add | apply h.sub | apply h.mul |
    apply h.inv

end Stability
