import Stability.Jet

/-! One straight-line calculation, used over the reals, over quartic
enclosures and for the Lipschitz estimate at the endpoint. -/
namespace Stability

structure Recipe (A : Type) where
  num : ℤ → ℤ → A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  inv : A → A
  root : A → A
  arc : A → A

structure RecipePlan (A : Type) where
  d : A
  e : A
  ρ : A
  S₀ : A
  S₁ : A
  T₀ : A
  T₁ : A

structure RecipePrice (A : Type) where
  flat : A
  quad : A
  pole : A

structure RecipeSide (A : Type) where
  D : A
  m : A
  X : A
  a : A
  e : A

section
variable {A : Type} (o : Recipe A)

local infixl:65 " +ᵣ " => o.add
local infixl:65 " -ᵣ " => o.sub
local infixl:70 " *ᵣ " => o.mul

def recipePlan (heavy : Bool) : RecipePlan A :=
  if heavy then
    ⟨o.num 47 200,o.num 1 1,o.num 7 10,o.num 7 5,o.num 113 100,o.num 8 25,o.num 17 20⟩
  else
    ⟨o.num 31 1000,o.num 0 1,o.num 2 1,o.num 5 1,o.num 1 1,o.num 2 1,o.num 11 20⟩

def recipeSq (x : A) := x *ᵣ x
def recipeDiv (x y : A) := x *ᵣ o.inv y

def recipeAngle (t Y : A) :=
  let z := o.inv (o.root Y)
  z *ᵣ o.arc (t *ᵣ z)

def recipeSize (s a b : A) :=
  let w := o.num 1 1 -ᵣ s
  o.root (recipeSq o a *ᵣ recipeSq o w +ᵣ recipeSq o b *ᵣ recipeSq o s)

def recipePrice (P : RecipePlan A) (s V : A) : RecipePrice A :=
  let S := recipeSize o s P.S₀ P.S₁
  let T := recipeSize o s P.T₀ P.T₁
  let w2 := recipeSq o (o.num 1 1 -ᵣ s)
  let p := o.num 34 25 *ᵣ P.e
  let q := w2 *ᵣ (o.inv (o.num 4 1 *ᵣ P.d) +ᵣ o.num 27 100 *ᵣ P.e)
  let t := recipeDiv o w2 (o.num 4 1 *ᵣ P.d *ᵣ V)
  let l := recipeDiv o (p +ᵣ recipeDiv o q (recipeSq o S)) (o.num 2 1 *ᵣ S)
  ⟨p *ᵣ S *ᵣ o.num 1 2 -ᵣ recipeDiv o (o.num 3 1 *ᵣ q) (o.num 2 1 *ᵣ S) +ᵣ
    recipeDiv o t (o.num 2 1 *ᵣ T) +ᵣ w2 *ᵣ l,l,t *ᵣ T *ᵣ o.num 1 2⟩

def recipeSide (c K s h u : A) : RecipeSide A :=
  let s2 := recipeSq o s
  let h2 := recipeSq o h
  let w2 := recipeSq o (o.num 1 1 -ᵣ s)
  let t := s *ᵣ h *ᵣ u
  let Z := s2 +ᵣ h2 -ᵣ o.num 2 1 *ᵣ t
  let D := o.root (w2 +ᵣ Z)
  let a := s2 +ᵣ recipeSq o K *ᵣ w2
  ⟨D,K *ᵣ D,recipeSq o c *ᵣ Z,
    a +ᵣ o.num 2 1 *ᵣ (o.num 1 1 -ᵣ c) *ᵣ (h2 -ᵣ t),
    a +ᵣ o.num 2 1 *ᵣ (o.num 1 1 +ᵣ c) *ᵣ (h2 -ᵣ t)⟩

def recipeGram (V s x y : A) :=
  recipeDiv o (recipeDiv o s (recipeSq o x +ᵣ recipeSq o y -ᵣ
    o.num 2 1 *ᵣ recipeSq o V *ᵣ recipeSq o s) +ᵣ o.inv (V *ᵣ (x +ᵣ y))) (x *ᵣ y)

def recipeDiagonal (L : RecipePrice A) (x : RecipeSide A) :=
  let M := x.m +ᵣ x.m
  let Y := o.num 4 1 *ᵣ x.X +ᵣ recipeSq o M
  let J := recipeDiv o (L.flat +ᵣ L.quad *ᵣ (x.X -ᵣ recipeSq o x.m)) M
  let F := (L.flat -ᵣ L.quad *ᵣ (x.X +ᵣ recipeSq o x.m)) *ᵣ recipeAngle o M Y
  let I := recipeAngle o (x.m *ᵣ x.e +ᵣ x.m *ᵣ x.a) (x.a *ᵣ x.e *ᵣ Y)
  o.num 2 1 *ᵣ (J -ᵣ F) +ᵣ L.pole *ᵣ (o.inv (M *ᵣ x.a) +ᵣ o.inv (M *ᵣ x.e) -ᵣ o.num 2 1 *ᵣ I)

def recipeLinear (L : RecipePrice A) (m n t D v : A) :=
  let M := m +ᵣ n
  let R := (recipeSq o m +ᵣ recipeSq o n) *ᵣ o.num 1 2
  let b := v *ᵣ o.num 1 2
  (L.flat +ᵣ L.quad *ᵣ (t -ᵣ R +ᵣ b)) *ᵣ recipeAngle o M (D +ᵣ recipeSq o M) -ᵣ
    recipeDiv o (L.quad *ᵣ b) M

def recipeInverse (m n D a b : A) :=
  recipeAngle o (m *ᵣ b +ᵣ n *ᵣ a) (a *ᵣ b *ᵣ (D +ᵣ recipeSq o (m +ᵣ n)))

def recipeCross (L : RecipePrice A) (x y : RecipeSide A) (c K s h u : A) :=
  let c2 := recipeSq o c
  let k2 := recipeSq o K
  let s2 := recipeSq o s
  let h2 := recipeSq o h
  let u2 := recipeSq o u
  let t := c2 *ᵣ (h2 -ᵣ s2)
  let D := o.num 4 1 *ᵣ c2 *ᵣ s2
  let F := o.num 4 1 *ᵣ c2 *ᵣ h2
  let v := o.num 4 1 *ᵣ k2 *ᵣ h2 *ᵣ u2
  let w := o.num 4 1 *ᵣ k2 *ᵣ s2 *ᵣ u2
  let a := recipeLinear o L x.m y.m t D v
  let b := recipeLinear o L x.m y.m (o.num 0 1 -ᵣ t) F w
  let J := recipeInverse o x.m y.m
  o.num 2 1 *ᵣ (a -ᵣ b) +ᵣ L.pole *ᵣ
    ((J D x.a y.a -ᵣ J F x.a y.e) -ᵣ (J F x.e y.a -ᵣ J D x.e y.e))

def recipeWeight (π' ρ K U s : A) :=
  recipeDiv o (recipeSq o s +ᵣ recipeSq o ρ *ᵣ recipeSq o (o.num 1 1 -ᵣ s))
    (o.num 16 1 *ᵣ π' *ᵣ ρ *ᵣ recipeSq o K *ᵣ (U *ᵣ recipeSq o U))

def recipeCore (P : RecipePlan A) (π' c K U V s h u : A) :=
  let L := recipePrice o P s V
  let x := recipeSide o c K s h u
  let y := recipeSide o c K s h (o.num 0 1 -ᵣ u)
  let D := recipeGram o V s x.D x.D *ᵣ recipeDiagonal o L x
  let E := recipeGram o V s y.D y.D *ᵣ recipeDiagonal o L y
  let F := o.num 2 1 *ᵣ recipeGram o V s x.D y.D *ᵣ recipeCross o L x y c K s h u
  recipeWeight o π' P.ρ K U s *ᵣ (D +ᵣ E +ᵣ F)

def recipeTop (heavy : Bool) (π' c s u : A) :=
  let K := o.root (o.num 1 1 -ᵣ recipeSq o c)
  let U := o.root (o.num 2 1 *ᵣ recipeDiv o c (o.num 1 1 +ᵣ c))
  let V := recipeDiv o (o.root (c *ᵣ (o.num 1 1 -ᵣ c))) K
  let B := o.inv ((o.num 1 1 +ᵣ c) *ᵣ recipeDiv o U K)
  recipeCore o (recipePlan o heavy) π' c K U V s (B *ᵣ (o.num 1 1 -ᵣ s)) u

def recipeFull (heavy : Bool) (π' c s u : A) :=
  recipeDiv o (recipeTop o heavy π' c s u) (o.num 1 1 -ᵣ s)

end

def jetRecipe : Recipe Jet := ⟨jetNum,jetAdd,jetSub,jetMul,jetInverse,jetRoot,jetArc⟩

end Stability
