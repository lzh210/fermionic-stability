import Stability.SlopeCover

/-! Two-point bounds for the nonlinear operations on the thin strip.
The estimate for a square root uses min(1,x) ≤ √x for x ≥ 0. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 780000

def upperArc (u : ℝ) := arcW (min u 1)

lemma upper_agrees : ArcAgreement upperArc := by
  intro u hu
  rw [upperArc,min_eq_left hu.2]

lemma upper_arc_lip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |upperArc x - upperArc y| ≤ |x-y| := by
  have hi (a : ℝ) (h : 0 < a) : min a 1 ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min h zero_lt_one,min_le_right _ _⟩
  apply (arc_w_lip (hi x hx) (hi y hy)).trans
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using
    abs_min_sub_min_le_max x (1:ℝ) y 1

lemma upper_arc_bounds {x : ℝ} (hx : 0 < x) : 0 < upperArc x ∧ upperArc x ≤ 2 :=
  arc_w_bounds ⟨lt_min hx zero_lt_one,min_le_right _ _⟩

variable {w : ℝ} {a : ℝ × ℝ} {u : SlopeJet}

lemma slope_cover_inverse (hw : 0 ≤ w) (ha : SlopeCovers w u a) :
    SlopeCovers w (slopeInverse u) (a.1⁻¹,a.2⁻¹) := by
  refine ⟨cover_inverse local_origin ha.left,cover_inverse local_origin ha.right,?_⟩
  intro h
  obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp h
  have he := of_decide_eq_true hl
  have he' : 0 < (jetLower u.value : ℝ) := by exact_mod_cast he
  have h₁ := cover_positive local_origin ha.left hu he
  have h₂ := cover_positive local_origin ha.right hu he
  have hd := jet_scale_real
  have hh := mul_le_mul (cover_lower local_origin ha.left hu)
    (cover_lower local_origin ha.right hu) he'.le (mul_pos h₁ hd).le
  apply slope_round hw (mul_pos he he)
  dsimp only
  simp only [Int.cast_mul]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
  rw [show (u.rate:ℝ)*jetScale*jetScale*w = (u.rate:ℝ)*w*(jetScale*jetScale) by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (ha.rate hu) (mul_pos hd hd).le)
  conv_lhs => rhs; rw [← abs_of_pos (mul_pos (mul_pos h₁ hd) (mul_pos h₂ hd))]
  conv_rhs => rhs; rw [← abs_of_pos (mul_pos hd hd)]
  rw [← abs_mul,← abs_mul,← abs_neg ((a.1-a.2)*(jetScale:ℝ)*(jetScale*jetScale))]
  congr 1
  field_simp
  ring

lemma lower_min_sqrt {v : Jet} {t : ℝ} (ha : Covers 0 0 v t) (hu : v.ok = true)
    (hp : 0 < t) :
    ((min jetScale (jetLower v):ℤ):ℝ) ≤ √t * jetScale := by
  have hd := jet_scale_real
  rw [Int.cast_min]
  rcases le_total t 1 with h|h
  · exact (min_le_right _ _).trans ((cover_lower local_origin ha hu).trans
      (mul_le_mul_of_nonneg_right ((Real.le_sqrt hp.le hp.le).mpr (by nlinarith)) hd.le))
  exact (min_le_left _ _).trans (le_mul_of_one_le_left hd.le (Real.one_le_sqrt.mpr h))

lemma slope_cover_root (hw : 0 ≤ w) (ha : SlopeCovers w u a) :
    SlopeCovers w (slopeRoot u) (√a.1,√a.2) := by
  refine ⟨cover_root local_origin ha.left,cover_root local_origin ha.right,?_⟩
  intro h
  obtain ⟨hg,_⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp hg
  have he := of_decide_eq_true hl
  have h₁ := cover_positive local_origin ha.left hu he
  have h₂ := cover_positive local_origin ha.right hu he
  have hd := jet_scale_real
  have hv := (lower_min_sqrt ha.left hu h₁).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sqrt_nonneg a.2)) hd.le)
  apply slope_round hw (lt_min jet_scale_pos he)
  dsimp only
  rw [Int.cast_mul,mul_right_comm (u.rate:ℝ) _ w]
  apply (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (ha.rate hu) hd.le)
  conv_lhs => rhs; rw [← abs_of_pos (mul_pos (add_pos (sqrt_pos.mpr h₁) (sqrt_pos.mpr h₂)) hd)]
  conv_rhs => rhs; rw [← abs_of_pos hd]
  rw [← abs_mul,← abs_mul]
  congr 1
  rw [mul_mul_mul_comm,mul_comm (_-_) (_+_),← sq_sub_sq,sq_sqrt h₁.le,sq_sqrt h₂.le,mul_assoc]

lemma cover_upper_arc {z : ℝ} (ha : Covers 0 0 u.value z) :
    Covers 0 0 (slopeArc u).value (upperArc z) := by
  intro h
  obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp h
  have hp := cover_positive local_origin ha hu (of_decide_eq_true hl)
  obtain ⟨h₁,h₂⟩ := upper_arc_bounds hp
  simp only [slopeArc,eval_affine,Int.cast_zero,mul_zero,add_zero]
  rw [abs_le]
  constructor <;> nlinarith only [mul_pos h₁ jet_scale_real,
    mul_le_mul_of_nonneg_right h₂ jet_scale_real.le]

lemma slope_cover_arc (ha : SlopeCovers w u a) :
    SlopeCovers w (slopeArc u) (upperArc a.1,upperArc a.2) := by
  refine ⟨cover_upper_arc ha.left,cover_upper_arc ha.right,?_⟩
  intro h
  obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp h
  have hp := cover_positive local_origin ha.left hu (of_decide_eq_true hl)
  have hq := cover_positive local_origin ha.right hu (of_decide_eq_true hl)
  refine le_trans ?_ (ha.rate hu)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (upper_arc_lip hp hq) (abs_nonneg _)

end
end Stability
