import Stability.GridLeaf

/-! Additivity on open intervals up to null sets. Transfer the leaf
inequality along the finite tree of splits of an integer rectangle. -/
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 810000

variable {a b c d t α : ℝ} {f : Plane → ℝ} {h : Bool} {q : RectBox} {k : ℤ}

lemma open_line_sum (g : ℝ → ℝ≥0∞) (ha : a ≤ t) (hb : t ≤ b) :
    (∫⁻ x in Ioo a b, g x) = (∫⁻ x in Ioo a t, g x) + ∫⁻ x in Ioo t b, g x := by
  simp_rw [setLIntegral_congr (μ:=volume) Ioo_ae_eq_Ioc]
  rw [← Ioc_union_Ioc_eq_Ioc ha hb,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

lemma rect_area_add_s (ha : a ≤ t) (hb : t ≤ b) (f : Plane → ℝ) (c d : ℝ) :
    rectArea f a b c d = rectArea f a t c d + rectArea f t b c d :=
  open_line_sum _ ha hb

lemma rect_area_add_u (hc : c ≤ t) (hd : t ≤ d) (hf : Measurable f) (a b : ℝ) :
    rectArea f a b c d = rectArea f a b c t + rectArea f a b t d := by
  unfold rectArea
  simp_rw [open_line_sum _ hc hd]
  rw [lintegral_add_left
    (hf.ennreal_ofReal.lintegral_prod_right' (ν:=volume.restrict (Ioo c t)))]

lemma grid_ok_ordered (g : GridOK h q k) : q.a < q.b ∧ q.c < q.d ∧ 0 ≤ k := by
  induction g with
  | leaf q k he hok =>
    exact ⟨he.1,he.2,mul_nonneg
      (mul_nonneg (sub_nonneg.mpr he.1.le) (sub_nonneg.mpr he.2.le)) (check_sign hok)⟩
  | splitS _ _ l r => exact ⟨l.1.trans r.1,l.2.1,add_nonneg l.2.2 r.2.2⟩
  | splitU _ _ l r => exact ⟨l.1,l.2.1.trans r.2.1,add_nonneg l.2.2 r.2.2⟩

lemma score_add {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    ENNReal.ofReal (scoreReal (i+j)) = ENNReal.ofReal (scoreReal i) + ENNReal.ofReal (scoreReal j) := by
  rw [← ENNReal.ofReal_add (score_nonneg hi) (score_nonneg hj)]
  simp only [scoreReal,Int.cast_add,add_div]

theorem grid_area_bound (ha : CriticalRatio α) (g : GridOK h q k) (hin : GridInside q) :
    gridArea (gridDensity α h) q ≤ ENNReal.ofReal (scoreReal k) := by
  induction g with
  | leaf q k he hok => exact leaf_area ha hin he hok
  | splitS l r hl hr =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hin
    obtain ⟨h₅,_,h₇⟩ := grid_ok_ordered l
    obtain ⟨h₆,_,h₈⟩ := grid_ok_ordered r
    rw [gridArea,rect_area_add_s (grid_lt h₅).le (grid_lt h₆).le,score_add h₇ h₈]
    exact add_le_add (hl ⟨h₁,h₆.le.trans h₂,h₃,h₄⟩) (hr ⟨h₁.trans h₅.le,h₂,h₃,h₄⟩)
  | splitU l r hl hr =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hin
    obtain ⟨_,h₅,h₇⟩ := grid_ok_ordered l
    obtain ⟨_,h₆,h₈⟩ := grid_ok_ordered r
    have hf : Measurable (gridDensity α h) := rectangle_meas _ _
    rw [gridArea,rect_area_add_u (grid_lt h₅).le (grid_lt h₆).le hf,score_add h₇ h₈]
    exact add_le_add (hl ⟨h₁,h₂,h₃,h₆.le.trans h₄⟩) (hr ⟨h₁,h₂,h₃.trans h₅.le,h₄⟩)

end
end Stability
