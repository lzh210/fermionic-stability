import Stability.JetCover

/-! Error propagation through truncated products and through the two
residual tests. No accuracy condition on either initial guess is needed. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

variable {x y a b : ℝ} {u v : Jet}

lemma cover_mul_tail (p : LocalPoint x y) (ha : Covers x y u a) (hb : Covers x y v b)
    (hu : u.ok = true) (hv : v.ok = true) :
    |a*jetScale*(b*jetScale) - evalQuartic x y (quarticMul u.p v.p)| ≤ (jetTail u v : ℝ) := by
  have h₁ := quartic_product_bound x y u.p v.p p
  have h₂ := abs_product_le (cover_size p ha hu) (hb hv)
  have h₃ := abs_product_le (ha hu) (eval_quartic_bound p v.p)
  rw [jetTail,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul]
  have h := abs_sum_le (abs_sum_le h₁ h₂) h₃
  exact le_trans (le_of_eq (congrArg abs (by ring))) h

theorem cover_mul (p : LocalPoint x y) (ha : Covers x y u a) (hb : Covers x y v b) :
    Covers x y (jetMul u v) (a*b) := by
  intro h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
  have ht := cover_mul_tail p ha hb hu hv
  have hi := abs_sum_le ht (quartic_round_bound p (quarticMul u.p v.p))
  rw [sub_add_sub_cancel] at hi
  apply le_of_mul_le_mul_right _ jet_scale_real
  conv_lhs => rhs; rw [← abs_of_pos jet_scale_real]
  rw [← abs_mul]
  change |(a*b*jetScale - evalQuartic x y (quarticShrink (quarticMul u.p v.p)))*jetScale| ≤
      ((16+jetTail u v/jetScale:ℤ):ℝ) * jetScale
  rw [show (a*b*(jetScale:ℝ) - evalQuartic x y (quarticShrink (quarticMul u.p v.p)))*jetScale =
      a*jetScale*(b*jetScale) - evalQuartic x y (quarticShrink (quarticMul u.p v.p))*jetScale by
        ring,Int.cast_add,Int.cast_ofNat]
  exact hi.trans (by linarith only [floor_mul_up (jetTail u v) jet_scale_pos])

lemma cover_quotient {k l : ℤ} (hl : 0 < l)
    (h : |a| * (l:ℝ) ≤ (k:ℝ)*jetScale) :
    |a| ≤ ((k*jetScale/l+1:ℤ):ℝ) := by
  have hv := floor_mul_up (k*jetScale) hl
  rw [Int.cast_mul] at hv
  rw [Int.cast_add,Int.cast_one]
  exact le_of_mul_le_mul_right (h.trans hv) (by exact_mod_cast hl)

lemma cover_one (x y : ℝ) : Covers x y (jetExact (quarticAffine jetScale 0 0)) 1 := by
  simpa only [div_self jet_scale_real.ne'] using cover_constant x y jetScale

lemma cover_inverse_with (p : LocalPoint x y) (ha : Covers x y u a) (q : Quartic) :
    Covers x y (jetInverseWith u q) a⁻¹ := by
  intro h
  obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp h
  have he := of_decide_eq_true hl
  have hp := cover_positive p ha hu he
  have hm := cover_sub (cover_one x y) (cover_mul p ha (cover_exact x y q))
  have hb := cover_size p hm (by simp [jetSub,jetMul,jetExact,hu])
  change |a⁻¹*(jetScale:ℝ) - evalQuartic x y q| ≤ _
  apply cover_quotient he
  apply (mul_le_mul_of_nonneg_left (cover_lower p ha hu) (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb jet_scale_real.le)
  have hd := jet_scale_real
  conv_lhs => rhs; rw [← abs_of_pos (mul_pos hp hd)]
  conv_rhs => rhs; rw [← abs_of_pos hd]
  rw [← abs_mul,← abs_mul]
  apply le_of_eq
  congr 1
  field_simp

theorem cover_inverse (p : LocalPoint x y) (ha : Covers x y u a) :
    Covers x y (jetInverse u) a⁻¹ := cover_inverse_with p ha _

lemma cover_root_with (p : LocalPoint x y) (ha : Covers x y u a) (q : Quartic) :
    Covers x y (jetRootWith u q) (√a) := by
  intro h
  obtain ⟨hg,hl⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu,hi⟩ := Bool.and_eq_true_iff.mp hg
  have he := of_decide_eq_true hl
  have hp := cover_positive p ha hu (of_decide_eq_true hi)
  have hc := cover_exact x y q
  have hq := cover_positive p hc rfl he
  have hb := cover_size p (cover_sub ha (cover_mul p hc hc)) (by simp [jetSub,jetMul,jetExact,hu])
  have hd := jet_scale_real
  have hq' : (jetLower (jetExact q) : ℝ) ≤ (√a+evalQuartic x y q/jetScale)*jetScale := by
    exact (cover_lower p hc rfl).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (sqrt_nonneg _)) hd.le)
  change |√a*(jetScale:ℝ) - evalQuartic x y q| ≤ _
  apply cover_quotient he
  apply (mul_le_mul_of_nonneg_left hq' (abs_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hd.le)
  conv_lhs => rhs; rw [← abs_of_pos (mul_pos (add_pos (sqrt_pos.mpr hp) hq) hd)]
  conv_rhs => rhs; rw [← abs_of_pos hd]
  rw [← abs_mul,← abs_mul]
  apply le_of_eq
  congr 1
  field_simp
  linear_combination (jetScale:ℝ)^2 * sq_sqrt hp.le

theorem cover_root (p : LocalPoint x y) (ha : Covers x y u a) :
    Covers x y (jetRoot u) (√a) := cover_root_with p ha _

end
end Stability
