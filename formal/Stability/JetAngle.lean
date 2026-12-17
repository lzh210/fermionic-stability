import Stability.ArcControl
import Stability.JetArithmetic
import Stability.RectGrid

/-! Unrestricted Taylor arithmetic for the angular function.
The extension is used only to make the enclosure valid for every real
input. On physical arguments it is definitionally the original factor. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 730000

def interiorArc (u : ℝ) := if u ∈ Ioc (0:ℝ) 1 then arcW u else arcPoly u

lemma interior_arc_approx (u : ℝ) : |interiorArc u - arcPoly u| ≤ 2*arcEps := by
  unfold interiorArc
  split
  · exact arc_w_poly ‹_›
  rw [sub_self,abs_zero]
  unfold arcEps; positivity

variable {x y a : ℝ} {v : Jet}

lemma cover_horner (p : LocalPoint x y) (ha : Covers x y v a)
    {l : List Jet} {r : List ℝ} (hh : List.Forall₂ (Covers x y) l r) :
    Covers x y (jetHorner l v) (arcEval r a) := by
  induction hh with
  | nil => simpa [jetHorner,arcEval] using cover_constant x y 0
  | cons h _ ih =>
    rw [jetHorner,arcEval]
    exact cover_add h (cover_mul p ha ih)

lemma cover_arc_list (x y : ℝ) : List.Forall₂ (Covers x y) jetArcList arcCoefficients := by
  unfold jetArcList arcCoefficients
  repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil
  · simpa only [Int.cast_ofNat] using cover_num x y 701031028462 579747993825 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 916929918376 1739243981475 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 485132086496 1739243981475 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 4381161344 27607047325 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 18124404736 193249331275 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 32890157056 579747993825 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 6731624448 193249331275 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 71917568 3312845679 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 229769216 16564228395 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 45613056 5521409465 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 41943040 9938537037 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 4194304 903503367 (by decide)
  · simpa only [Int.cast_ofNat] using cover_num x y 33554432 7529194725 (by decide)

lemma cover_arc_poly (p : LocalPoint x y) (ha : Covers x y v a) :
    Covers x y (jetHorner jetArcList (jetSub (jetNum 1 2) v)) (arcPoly a) := by
  have h : Covers x y (jetNum 1 2) (1/2) := by
    simpa using cover_num x y 1 2 (by decide)
  exact cover_horner p (cover_sub h ha) (cover_arc_list x y)

theorem cover_arc (p : LocalPoint x y) (ha : Covers x y v a) :
    Covers x y (jetArc v) (interiorArc a) := by
  intro ho
  have h := cover_arc_poly p ha ho
  have hb := abs_product_le (interior_arc_approx a) (le_of_eq (abs_of_pos jet_scale_real))
  have he := abs_sum_le h hb
  have hs : 2*arcEps*(jetScale:ℝ) ≤ ((2*jetScale/579168825+1:ℤ):ℝ) := by
    have hu := real_le_floor_add (2*jetScale) (by decide : (0:ℤ) < 579168825)
    unfold arcEps
    push_cast at hu ⊢
    linarith
  simp only [jetArc,Int.cast_add]
  exact (le_trans (le_of_eq (congrArg abs (by ring))) he).trans (add_le_add le_rfl
    (by rw [Int.cast_add] at hs; exact hs))

end
end Stability
