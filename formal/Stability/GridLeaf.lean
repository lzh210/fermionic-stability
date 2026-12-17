import Stability.BoxIntegral

/-! From a single integer check to an integral inequality for the
physical integrand. Grid normalization is exact. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 785000

def GridInside (q : RectBox) :=
  0 ≤ q.a ∧ q.b ≤ gridScale ∧ 0 ≤ q.c ∧ q.d ≤ gridScale

def gridDensity (α : ℝ) (h : Bool) := rectangleDensity (physicalMass h α) (physicalPlan h)

variable {a b : ℤ} {α x y : ℝ} {h : Bool} {q : RectBox} {k : ℤ}

lemma grid_lt (h : a < b) : gridReal a < gridReal b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) grid_scale_real

lemma cell_in_range (ha : 0 ≤ a) (hb : b ≤ gridScale) (ht : a < b) (hx : x ∈ unitLine) :
    toCell (gridReal a) (gridReal b) x ∈ Ioo (0:ℝ) 1 := by
  have hs := to_cell_range (grid_lt ht) hx
  have h₁ : 0 ≤ gridReal a := div_nonneg (by exact_mod_cast ha) grid_scale_real.le
  have h₂ : gridReal b ≤ 1 := (div_le_one grid_scale_real).mpr (by exact_mod_cast hb)
  exact ⟨h₁.trans_lt hs.1,hs.2.trans_le h₂⟩

lemma score_units (q : RectBox) (k : ℤ) :
    ((gridReal q.b-gridReal q.a)/2) * (((gridReal q.d-gridReal q.c)/2) *
      ((4*(k:ℝ)/45)/jetScale)) = scoreReal (boxScore q k) := by
  unfold gridReal scoreReal boxScore
  push_cast
  ring

lemma score_mono {i j : ℤ} (hi : i ≤ j) : scoreReal i ≤ scoreReal j :=
  div_le_div_of_nonneg_right (by exact_mod_cast hi)
    (by have := jet_scale_real; positivity)

lemma score_nonneg (hi : 0 ≤ k) : 0 ≤ scoreReal k := by
  simpa only [scoreReal,Int.cast_zero,zero_div] using score_mono hi

lemma check_sign (hok : boxCheck h q k = true) : 0 ≤ k :=
  (jet_mean_nonneg (boxResult h q)).trans (of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2)

lemma cell_jet_upper (ha : CriticalRatio α) (hin : GridInside q)
    (he : q.a < q.b ∧ q.c < q.d) (hok : boxCheck h q k = true)
    (hx : x ∈ unitLine) (hy : y ∈ unitLine) :
    gridDensity α h (toCell (gridReal q.a) (gridReal q.b) x,
      toCell (gridReal q.c) (gridReal q.d) y) ≤ jetTop (boxResult h q) x y/jetScale := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hin
  have hs := cell_in_range h₁ h₂ he.1 hx
  have hu := cell_in_range h₃ h₄ he.2 hy
  obtain ⟨hc,hc'⟩ := physical_mass_range ha h
  have hg : StripPhysical (physicalMass h α) (toCell (gridReal q.a) (gridReal q.b) x)
      (toCell (gridReal q.c) (gridReal q.d) y) :=
    ⟨hc,hc',hs.1.le,hs.2.le,(abs_of_pos hu.1).le.trans hu.2.le⟩
  rw [gridDensity,← recipe_rectangle_eq interior_agrees h hg]
  exact jet_top_upper (grid_input ha h q ⟨in_standard hx,in_standard hy⟩)
    (Bool.and_eq_true_iff.mp hok).1

theorem leaf_area (ha : CriticalRatio α) (hin : GridInside q)
    (he : q.a < q.b ∧ q.c < q.d) (hok : boxCheck h q k = true) :
    gridArea (gridDensity α h) q ≤ ENNReal.ofReal (scoreReal (boxScore q k)) := by
  have hp : 0 ≤ (gridReal q.b-gridReal q.a)/2 := half_pos (sub_pos.mpr (grid_lt he.1)) |>.le
  have ht : 0 ≤ (gridReal q.d-gridReal q.c)/2 := half_pos (sub_pos.mpr (grid_lt he.2)) |>.le
  have hk : jetMean45 (boxResult h q) ≤ k := of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
  have hg : boxScore q (jetMean45 (boxResult h q)) ≤ boxScore q k :=
    mul_le_mul_of_nonneg_left hk (mul_nonneg (sub_nonneg.mpr he.1.le) (sub_nonneg.mpr he.2.le))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (score_mono hg))
  rw [gridArea,rect_area_cell (grid_lt he.1) (grid_lt he.2),← score_units,
    ENNReal.ofReal_mul hp,ENNReal.ofReal_mul ht,← jet_area]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  apply setLIntegral_mono' measurableSet_Ioo
  intro x hx
  apply setLIntegral_mono' measurableSet_Ioo
  intro y hy
  exact ENNReal.ofReal_le_ofReal (cell_jet_upper ha hin he hok hx hy)

end
end Stability
