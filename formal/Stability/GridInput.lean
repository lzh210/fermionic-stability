import Stability.RecipeContractions

/-! Physical parameter enclosures and the exact affine variables in a
grid cell. The mass interval follows from the critical equation. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 710000

def massLow (h : Bool) : ℤ := if h then 931539511991609 else 68460488008388
def massHigh (h : Bool) : ℤ := if h then 931539511991612 else 68460488008391
def gridReal (n : ℤ) : ℝ := (n:ℝ)/gridScale
def toCell (a b t : ℝ) := (a+b)/2+(b-a)/2*t

lemma grid_scale_pos : 0 < gridScale := by decide
lemma grid_scale_real : 0 < (gridScale:ℝ) := by exact_mod_cast grid_scale_pos
lemma grid_factor_eq : (gridFactor:ℝ) * (2*gridScale) = jetScale := by
  exact_mod_cast (show gridFactor*(2*gridScale) = jetScale by decide)

lemma input_pi_bounds :
    3141592653589793238/1000000000000000000 ≤ π ∧ π ≤ 3141592653589793239/1000000000000000000 := by
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

lemma input_light_bounds {α : ℝ} (h : CriticalRatio α) :
    68460488008388/1000000000000000 ≤ 1/(1+α) ∧ 1/(1+α) ≤ 68460488008391/1000000000000000 := by
  obtain ⟨ha,hb⟩ := critical_ratio_bracket h
  have hp := h.1
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith

lemma physical_mass_bounds {α : ℝ} (h : CriticalRatio α) (b : Bool) :
    (massLow b:ℝ)/1000000000000000 ≤ physicalMass b α ∧
    physicalMass b α ≤ (massHigh b:ℝ)/1000000000000000 := by
  obtain ⟨hl,hh⟩ := input_light_bounds h
  rw [one_div] at hl hh
  cases b <;> norm_num [massLow,massHigh,physicalMass] <;> constructor <;> linarith

lemma physical_mass_range {α : ℝ} (h : CriticalRatio α) (b : Bool) :
    0 < physicalMass b α ∧ physicalMass b α < 1 := by
  obtain ⟨hl,hh⟩ := input_light_bounds h
  cases b <;> simp only [physicalMass,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith

lemma pi_jet (x y : ℝ) : Covers x y boxPi π := by
  apply cover_interval x y (by decide)
  · simpa only [Int.cast_ofNat] using input_pi_bounds.1
  simpa only [Int.cast_ofNat] using input_pi_bounds.2

lemma mass_jet {α : ℝ} (h : CriticalRatio α) (b : Bool) (x y : ℝ) :
    Covers x y (boxMass b) (physicalMass b α) := by
  have he : boxMass b = jetInterval (massLow b) (massHigh b) 1000000000000000 := by
    cases b <;> rfl
  rw [he]
  apply cover_interval x y (by decide)
  · simpa only [Int.cast_ofNat] using (physical_mass_bounds h b).1
  simpa only [Int.cast_ofNat] using (physical_mass_bounds h b).2

lemma grid_coord (a b : ℤ) (t : ℝ) :
    toCell (gridReal a) (gridReal b) t * jetScale =
    ((a:ℝ)+b)*gridFactor + ((b:ℝ)-a)*gridFactor*t := by
  rw [← grid_factor_eq,gridReal,gridReal,toCell]
  have hg := grid_scale_real
  field_simp

lemma box_s_cover (q : RectBox) (x y : ℝ) :
    Covers x y (boxS q) (toCell (gridReal q.a) (gridReal q.b) x) := by
  intro _
  simp only [grid_coord,boxS,jetExact,eval_affine,Int.cast_mul,Int.cast_add,Int.cast_sub,
    Int.cast_zero,zero_mul,add_zero,sub_self,abs_zero,le_refl]

lemma box_u_cover (q : RectBox) (x y : ℝ) :
    Covers x y (boxU q) (toCell (gridReal q.c) (gridReal q.d) y) := by
  intro _
  simp only [grid_coord,boxU,jetExact,eval_affine,Int.cast_mul,Int.cast_add,Int.cast_sub,
    Int.cast_zero,zero_mul,zero_add,sub_self,abs_zero,le_refl]

theorem grid_input {α x y : ℝ} (h : CriticalRatio α) (b : Bool) (q : RectBox)
    (p : LocalPoint x y) :
    Covers x y (boxResult b q)
      (recipeFull (realRecipe interiorArc) b π (physicalMass b α)
        (toCell (gridReal q.a) (gridReal q.b) x) (toCell (gridReal q.c) (gridReal q.d) y)) :=
  rel_full (jet_relation p) b (pi_jet x y) (mass_jet h b x y)
    (box_s_cover q x y) (box_u_cover q x y)

end
end Stability
