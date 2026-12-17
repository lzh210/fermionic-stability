import Stability.GridVerified
import Stability.SlopeJet

/-! Semantics of the endpoint calculation. At the two inputs the
values lie in a common interval. The last field also controls their
difference at the prescribed distance w. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 690000

structure SlopeCovers (w : ℝ) (v : SlopeJet) (a : ℝ × ℝ) : Prop where
  left : Covers 0 0 v.value a.1
  right : Covers 0 0 v.value a.2
  rate : v.value.ok = true → |(a.1-a.2)*jetScale| ≤ (v.rate:ℝ)*w

lemma local_origin : LocalPoint 0 0 := ⟨by norm_num,by norm_num⟩

variable {w : ℝ} {a b : ℝ × ℝ} {u v : SlopeJet}

lemma slope_constant {t : Jet} {z : ℝ} (w : ℝ) (hz : Covers 0 0 t z) :
    SlopeCovers w (slopeConst t) (z,z) :=
  ⟨hz,hz,by simp [slopeConst]⟩

lemma slope_cover_add (ha : SlopeCovers w u a) (hb : SlopeCovers w v b) :
    SlopeCovers w (slopeAdd u v) (a.1+b.1,a.2+b.2) := by
  refine ⟨cover_add ha.left hb.left,cover_add ha.right hb.right,?_⟩
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  simp only [slopeAdd,Int.cast_add,add_sub_add_comm a.1 b.1 a.2 b.2,add_mul]
  have ht := abs_sum_le (ha.rate h₁) (hb.rate h₂)
  simpa only [sub_mul] using ht

lemma slope_cover_sub (ha : SlopeCovers w u a) (hb : SlopeCovers w v b) :
    SlopeCovers w (slopeSub u v) (a.1-b.1,a.2-b.2) := by
  refine ⟨cover_sub ha.left hb.left,cover_sub ha.right hb.right,?_⟩
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  simp only [slopeSub,Int.cast_add,sub_sub_sub_comm a.1 b.1 a.2 b.2,
    sub_mul (a.1-a.2) (b.1-b.2),add_mul]
  exact (abs_sub _ _).trans (add_le_add (ha.rate h₁) (hb.rate h₂))

lemma slope_round {x : ℝ} {m n : ℤ} (hw : 0 ≤ w) (hn : 0 < n)
    (hh : |x| * (n:ℝ) ≤ (m:ℝ)*w) :
    |x| ≤ ((m/n+1:ℤ):ℝ)*w := by
  rw [Int.cast_add,Int.cast_one]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by exact_mod_cast hn)
  rw [mul_right_comm _ w]
  exact hh.trans (mul_le_mul_of_nonneg_right (floor_mul_up m hn) hw)

lemma slope_cover_mul (hw : 0 ≤ w) (ha : SlopeCovers w u a) (hb : SlopeCovers w v b) :
    SlopeCovers w (slopeMul u v) (a.1*b.1,a.2*b.2) := by
  refine ⟨cover_mul local_origin ha.left hb.left,cover_mul local_origin ha.right hb.right,?_⟩
  intro h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
  apply slope_round hw jet_scale_pos
  have h₁ := abs_product_le (cover_size local_origin ha.left hu) (hb.rate hv)
  have h₂ := abs_product_le (ha.rate hu) (cover_size local_origin hb.right hv)
  have hh := abs_sum_le h₁ h₂
  dsimp only
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul]
  conv_lhs => rhs; rw [← abs_of_pos jet_scale_real]
  rw [← abs_mul]
  convert hh using 1
  · congr 1; ring
  ring

end
end Stability
