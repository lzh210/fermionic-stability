import Stability.QuarticProduct
import Stability.Jet

/-! Integer floor division, including negative coefficients. -/
open Real Set
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

lemma jet_scale_pos : 0 < jetScale := by decide
lemma jet_scale_real : 0 < (jetScale : ℝ) := by exact_mod_cast jet_scale_pos

lemma floor_mul_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a/b:ℤ):ℝ) * (b:ℝ) ≤ (a:ℝ) := by exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma floor_mul_up (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ) ≤ (((a/b:ℤ):ℝ)+1) * (b:ℝ) := by exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

lemma floor_le_real (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/(b:ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hb)).mpr (floor_mul_le a hb)

lemma real_le_floor_add (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ ((a/b:ℤ):ℝ)+1 :=
  (div_le_iff₀ (by exact_mod_cast hb)).mpr (floor_mul_up a hb)

lemma round_abs (a : ℤ) : |a-a/jetScale*jetScale| ≤ jetScale := by
  have h := Int.ediv_mul_le a jet_scale_pos.ne'
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [Int.lt_ediv_add_one_mul_self a jet_scale_pos]

def quarticRescale (q : Quartic) : Quartic :=
  ⟨q.a00*jetScale,q.a10*jetScale,q.a01*jetScale,
    q.a20*jetScale,q.a11*jetScale,q.a02*jetScale,
    q.a30*jetScale,q.a21*jetScale,q.a12*jetScale,q.a03*jetScale,
    q.a40*jetScale,q.a31*jetScale,q.a22*jetScale,q.a13*jetScale,q.a04*jetScale⟩

lemma quartic_rescale_eval (x y : ℝ) (q : Quartic) :
    evalQuartic x y (quarticRescale q) = evalQuartic x y q * jetScale := by
  simp only [evalQuartic,evalRest,evalD1,evalD2,evalD3,evalD4,quarticRescale,Int.cast_mul]
  ring

lemma quartic_round_size (q : Quartic) :
    quarticSize (quarticSub q (quarticRescale (quarticShrink q))) ≤ 15*jetScale := by
  simp only [quarticSize,quarticRest,quarticD0,quarticD1,quarticD2,quarticD3,quarticD4,
    quarticSub,quarticRescale,quarticShrink,Int.natCast_natAbs]
  linarith only [round_abs q.a00,round_abs q.a10,round_abs q.a01,round_abs q.a20,
    round_abs q.a11,round_abs q.a02,round_abs q.a30,round_abs q.a21,
    round_abs q.a12,round_abs q.a03,round_abs q.a40,round_abs q.a31,
    round_abs q.a22,round_abs q.a13,round_abs q.a04]

lemma quartic_round_bound {x y : ℝ} (p : LocalPoint x y) (q : Quartic) :
    |evalQuartic x y q - evalQuartic x y (quarticShrink q)*jetScale| ≤
      15*(jetScale:ℝ) := by
  rw [← quartic_rescale_eval,← eval_quartic_sub]
  exact (eval_quartic_bound p _).trans (by exact_mod_cast quartic_round_size q)

end
end Stability
