import Stability.JetRounding

/-! Pointwise semantics of an integer enclosure, with explicit
checks on all input intervals. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 630000

def Covers (x y : ℝ) (v : Jet) (a : ℝ) : Prop :=
  v.ok = true → |a*jetScale - evalQuartic x y v.p| ≤ (v.err:ℝ)

variable {x y a b : ℝ} {u v : Jet}

lemma cover_exact (x y : ℝ) (q : Quartic) :
    Covers x y (jetExact q) (evalQuartic x y q/jetScale) := by
  intro _
  rw [div_mul_cancel₀ _ jet_scale_real.ne']
  simp [jetExact]

lemma cover_constant (x y : ℝ) (m : ℤ) :
    Covers x y (jetExact (quarticAffine m 0 0)) (m/jetScale : ℝ) := by
  simpa only [eval_affine,Int.cast_zero,zero_mul,add_zero] using
    cover_exact x y (quarticAffine m 0 0)

lemma cover_num (x y : ℝ) (m n : ℤ) (hn : 0 < n) :
    Covers x y (jetNum m n) ((m:ℝ)/n) := by
  intro _
  simp only [jetNum,eval_affine,Int.cast_one,Int.cast_zero,zero_mul,add_zero]
  have h₁ := floor_le_real (m*jetScale) hn
  have h₂ := real_le_floor_add (m*jetScale) hn
  rw [Int.cast_mul] at h₁ h₂
  rw [abs_le,div_mul_eq_mul_div]
  constructor <;> linarith

lemma cover_interval (x y : ℝ) {l h n : ℤ} (hn : 0 < n)
    (hl : (l:ℝ)/n ≤ a) (hh : a ≤ (h:ℝ)/n) :
    Covers x y (jetInterval l h n) a := by
  intro _
  simp only [jetInterval,eval_affine,Int.cast_zero,zero_mul,add_zero,Int.cast_add,
    Int.cast_ofNat]
  have h₁ := floor_le_real (l*jetScale) hn
  have h₂ := real_le_floor_add (l*jetScale) hn
  have h₃ := real_le_floor_add ((h-l)*jetScale) hn
  rw [Int.cast_mul] at h₁ h₂ h₃
  rw [Int.cast_sub] at h₃
  have ha := mul_le_mul_of_nonneg_right hl jet_scale_real.le
  have hb := mul_le_mul_of_nonneg_right hh jet_scale_real.le
  rw [div_mul_eq_mul_div] at ha hb
  rw [sub_mul,sub_div] at h₃
  rw [abs_le]
  constructor <;> linarith

lemma cover_add (ha : Covers x y u a) (hb : Covers x y v b) :
    Covers x y (jetAdd u v) (a+b) := by
  intro h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
  change |(a+b)*(jetScale:ℝ) - evalQuartic x y (quarticAdd u.p v.p)| ≤ ((u.err+v.err:ℤ):ℝ)
  rw [eval_quartic_add,Int.cast_add,add_mul,add_sub_add_comm]
  exact abs_sum_le (ha hu) (hb hv)

lemma cover_sub (ha : Covers x y u a) (hb : Covers x y v b) :
    Covers x y (jetSub u v) (a-b) := by
  intro h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
  change |(a-b)*(jetScale:ℝ) - evalQuartic x y (quarticSub u.p v.p)| ≤ ((u.err+v.err:ℤ):ℝ)
  rw [eval_quartic_sub,Int.cast_add,sub_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (ha hu) (hb hv))

lemma cover_err (ha : Covers x y u a) (hu : u.ok = true) : 0 ≤ (u.err:ℝ) :=
  (abs_nonneg _).trans (ha hu)

lemma cover_lower (p : LocalPoint x y) (ha : Covers x y u a) (hu : u.ok = true) :
    (jetLower u:ℝ) ≤ a*jetScale := by
  have h₁ := (abs_le.mp (ha hu)).1
  have h₂ := (abs_le.mp (eval_rest_bound p u.p)).1
  rw [evalQuartic] at h₁
  rw [jetLower,Int.cast_sub,Int.cast_sub]
  linarith

lemma cover_size (p : LocalPoint x y) (ha : Covers x y u a) (hu : u.ok = true) :
    |a*jetScale| ≤ (jetSize u:ℝ) := by
  rw [jetSize,Int.cast_add]
  simpa only [add_sub_cancel] using
    abs_sum_le (eval_quartic_bound p u.p) (ha hu)

lemma cover_positive (p : LocalPoint x y) (ha : Covers x y u a)
    (hu : u.ok = true) (he : 0 < jetLower u) : 0 < a := by
  have h : 0 < (jetLower u:ℝ) := by exact_mod_cast he
  exact pos_of_mul_pos_left (h.trans_le (cover_lower p ha hu)) jet_scale_real.le

end
end Stability
