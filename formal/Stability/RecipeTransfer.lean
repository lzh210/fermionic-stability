import Stability.RecipeRel

/-! Transport of the three contractions and their signed sum. -/
namespace Stability
set_option maxHeartbeats 920000

variable {A B : Type} {o : Recipe A} {p : Recipe B} {R : A → B → Prop} (h : RecipeRel o p R)
include h

lemma rel_diagonal {L M X Y} (hl : PriceRel R L M) (hx : SideRel R X Y) :
    R (recipeDiagonal o L X) (recipeDiagonal p M Y) := by
  obtain ⟨_,_,_⟩ := hl
  obtain ⟨_,_,_,_,_⟩ := hx
  dsimp only [recipeDiagonal]
  repeat' first | assumption | apply h.num; decide | apply rel_angle h | apply h.add |
    apply h.sub | apply h.mul | apply h.inv

lemma rel_linear {L M m m' n n' t t' D D' v v'}
    (hl : PriceRel R L M) (hm : R m m') (hn : R n n')
    (ht : R t t') (hd : R D D') (hv : R v v') :
    R (recipeLinear o L m n t D v) (recipeLinear p M m' n' t' D' v') := by
  obtain ⟨_,_,_⟩ := hl
  dsimp only [recipeLinear]
  repeat' first | assumption | apply h.num; decide | apply rel_angle h | apply h.add |
    apply h.sub | apply h.mul | apply h.inv

lemma rel_inverse {m m' n n' D D' a a' b b'}
    (hm : R m m') (hn : R n n') (hd : R D D') (ha : R a a') (hb : R b b') :
    R (recipeInverse o m n D a b) (recipeInverse p m' n' D' a' b') :=
  rel_angle h (h.add (h.mul hm hb) (h.mul hn ha))
    (h.mul (h.mul ha hb) (h.add hd (rel_sq h (h.add hm hn))))

lemma rel_cross {L M X X' Y Y' c c' K K' s s' b b' u u'}
    (hl : PriceRel R L M) (hx : SideRel R X X') (hy : SideRel R Y Y')
    (hc : R c c') (hk : R K K') (hs : R s s') (hb : R b b') (hu : R u u') :
    R (recipeCross o L X Y c K s b u) (recipeCross p M X' Y' c' K' s' b' u') := by
  have := hl.pole
  obtain ⟨_,_,_,_,_⟩ := hx
  obtain ⟨_,_,_,_,_⟩ := hy
  dsimp only [recipeCross]
  repeat' first | assumption | apply h.num; decide | apply rel_linear h | apply rel_inverse h |
    apply h.add | apply h.sub | apply h.mul

lemma rel_weight {π₀ π₁ ρ ρ' K K' U U' s s'}
    (hπ : R π₀ π₁) (hr : R ρ ρ') (hk : R K K') (hu : R U U') (hs : R s s') :
    R (recipeWeight o π₀ ρ K U s) (recipeWeight p π₁ ρ' K' U' s') := by
  unfold recipeWeight
  repeat' first | assumption | apply h.num; decide | apply h.add | apply h.sub |
    apply h.mul | apply h.inv

lemma rel_core {P Q π₀ π₁ c c' K K' U U' V V' s s' b b' u u'}
    (hp : PlanRel R P Q) (hπ : R π₀ π₁) (hc : R c c') (hk : R K K')
    (hU : R U U') (hV : R V V') (hs : R s s') (hb : R b b') (hu : R u u') :
    R (recipeCore o P π₀ c K U V s b u) (recipeCore p Q π₁ c' K' U' V' s' b' u') := by
  have hl := rel_price h hp hs hV
  have hx := rel_side h hc hk hs hb hu
  have hy := rel_side h hc hk hs hb (h.sub (h.num 0 1 (by decide)) hu)
  exact h.mul (rel_weight h hπ hp.scale hk hU hs)
    (h.add (h.add
      (h.mul (rel_gram h hV hs hx.D hx.D) (rel_diagonal h hl hx))
      (h.mul (rel_gram h hV hs hy.D hy.D) (rel_diagonal h hl hy)))
    (h.mul (h.mul (h.num 2 1 (by decide)) (rel_gram h hV hs hx.D hy.D))
      (rel_cross h hl hx hy hc hk hs hb hu)))

theorem rel_top (heavy : Bool) {π₀ π₁ c c' s s' u u'}
    (hπ : R π₀ π₁) (hc : R c c') (hs : R s s') (hu : R u u') :
    R (recipeTop o heavy π₀ c s u) (recipeTop p heavy π₁ c' s' u') := by
  have h₁ := h.num 1 1 (by decide)
  have hK := h.root (h.sub h₁ (rel_sq h hc))
  have hU := h.root (h.mul (h.num 2 1 (by decide)) (rel_div h hc (h.add h₁ hc)))
  have hV := rel_div h (h.root (h.mul hc (h.sub h₁ hc))) hK
  have hB := h.inv (h.mul (h.add h₁ hc) (rel_div h hU hK))
  exact rel_core h (rel_plan h heavy) hπ hc hK hU hV hs (h.mul hB (h.sub h₁ hs)) hu

theorem rel_full (heavy : Bool) {π₀ π₁ c c' s s' u u'}
    (hπ : R π₀ π₁) (hc : R c c') (hs : R s s') (hu : R u u') :
    R (recipeFull o heavy π₀ c s u) (recipeFull p heavy π₁ c' s' u') :=
  rel_div h (rel_top h heavy hπ hc hs hu) (h.sub (h.num 1 1 (by decide)) hs)

end Stability
