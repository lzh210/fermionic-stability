import Stability.TrimerAnnulus

/-! A finite annulus with strictly negative net trimer energy whenever
the row exceeds one. The proof needs no numerical choice of cutoff. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

lemma gain_select_radius {A C M : ℝ} (ha : 0 < A) (hc : A < C) (hm : 1 < M) :
    ∃ R : ℝ, M^2 < R ∧ A*(4*π*log R) < 4*π*log ((R/M)/M)*C := by
  have hp := Real.log_pos hm
  have hq := sub_pos.mpr hc
  have hM := zero_lt_one.trans hm
  let l := 1+2*A*log M/(C-A)
  have hl : 0 < l := by unfold l; positivity
  have he : l*(C-A) = (C-A)+2*A*log M := by
    unfold l; field_simp
  refine ⟨M^2*exp l,lt_mul_of_one_lt_right (by positivity) (Real.one_lt_exp_iff.mpr hl),?_⟩
  rw [show M^2*exp l/M/M = exp l by field_simp,
    Real.log_mul (by positivity) (exp_pos _).ne', Real.log_pow,Real.log_exp]
  norm_num
  have hs : A*(2*log M+l)<l*C := by linarith
  linarith [mul_lt_mul_of_pos_left hs pi_pos]

def trimerDiagonal (a R : ℝ) (p : Momentum) :=
  √(1-a^2)*‖p‖*(‖p‖^2*(shellWeight 1 R p)^2)

lemma shell_square (R : ℝ) (p : Momentum) :
    ‖p‖*(‖p‖^2*(shellWeight 1 R p)^2) = shellWeight 1 R p := by
  by_cases hp : p ∈ annulus 1 R
  · have hh := zero_lt_one.trans_le hp.1
    rw [shell_weight_on hp]
    field_simp
  rw [shell_weight_off hp]
  ring

lemma trimer_diag_integral (a : ℝ) {R : ℝ} (hR : 1 < R) :
    Integrable (trimerDiagonal a R) ∧
    (∫ p, trimerDiagonal a R p) = √(1-a^2)*(4*π*log R) := by
  have he : trimerDiagonal a R = fun p => √(1-a^2)*shellWeight 1 R p := by
    funext p
    rw [trimerDiagonal,mul_assoc,shell_square]
  obtain ⟨hi,hv⟩ := shell_weight_integral zero_lt_one hR
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hv,div_one]

theorem trimer_negative {a : ℝ} (ha : 0 < a) (hb : a < 1) (hg : 1 < angularNorm a) :
    ∃ R : ℝ, 1 < R ∧
      (∫ p, trimerDiagonal a R p) - 1/(2*π^2)*(∫ x, trimerGain a R x) < 0 := by
  obtain ⟨M,hM,hg'⟩ := ann_row_witness ha hb hg
  have hp : 0 < 1-a^2 := by nlinarith
  obtain ⟨R,hR,hk⟩ := gain_select_radius (by positivity) hg' hM
  have hr : 1 < R := by nlinarith
  have ht := hk.trans_le (trimer_gain_bound ha hb hM hR)
  refine ⟨R,hr,?_⟩
  rw [(trimer_diag_integral a hr).2,sub_neg,one_div,← div_eq_inv_mul,
    lt_div_iff₀ (by positivity : 0 < 2*π^2)]
  linarith only [ht]

theorem supercritical_trimer {r a : ℝ} (hr : 0 < r) (he : row r = 1)
    (ha : 0 < a) (hb : a < 1) (h : ratio r < a/(1-a)) :
    ∃ R : ℝ, 1 < R ∧
      (∫ p, trimerDiagonal a R p) - 1/(2*π^2)*(∫ x, trimerGain a R x) < 0 := by
  have hh := angular_threshold hr he ha hb
  exact trimer_negative ha hb (lt_of_not_ge fun hg => h.not_ge (hh.mp hg))

end
end Stability
