import Stability.TrioCore

/-! Pairing a fixed compact trimer charge with an arbitrary charge is
continuous in the unweighted L² norm. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 660000

def trioDiagTest (P : LabPoint) (u v : Vector3) (x : Momentum) :=
  singleD P.a P.μ x * (u x * conj (v x)).re
def trioContact (P : LabPoint) (v : Vector3) (p : Pair3) :=
  trioKernel P.a P.μ P.μ p * ‖v p.2‖^2
def trioCrossTest (P : LabPoint) := mixedPair (physicalSingle P.a P.μ)
def trioTest (P : LabPoint) (u v : Vector3) :=
  (∫ x, trioDiagTest P u v x) + (∫ p, trioCrossTest P u v p)

variable {u v : Momentum → ℂ} {R : ℝ}

lemma trio_diag_test_bound (P : LabPoint) (hu : TrioInitial u) (hv : TrioInitial v)
    (hr : TrioBounded R v) :
    Integrable (trioDiagTest P u v) ∧
    ‖∫ x, trioDiagTest P u v x‖^2 ≤ massNorm u * ∫ x, (singleD P.a P.μ x)^2*‖v x‖^2 := by
  have hm := hu.1
  have hn := hv.1
  have hi : Integrable (fun x => (singleD P.a P.μ x)^2*‖v x‖^2) := by
    apply ((trio_initial_iff.mp hv).2.const_mul (R^2+P.μ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold singleD; fun_prop
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases he : v x = 0
    · simp [he]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [trio_D_sq P.pos P.small P.shift.le]
    linarith only [pow_le_pow_left₀ (norm_nonneg x) (hr x he).le 2,
      mul_nonneg (sq_nonneg P.a) (sq_nonneg ‖x‖)]
  apply integral_quadratic _ (trio_initial_iff.mp hu).2 hi
  · filter_upwards with x
    refine ⟨sq_nonneg _,by positivity,?_⟩
    rw [trioDiagTest,Real.norm_eq_abs,sq_abs,mul_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (u x*conj (v x))) 2
    rw [sq_abs,norm_mul,Complex.norm_conj,mul_pow] at hh
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  apply Measurable.aestronglyMeasurable
  unfold trioDiagTest singleD
  fun_prop

lemma trio_contact_integrable (P : LabPoint) (hv : TrioInitial v) : Integrable (trioContact P v) := by
  have h := trio_kernel_exact P.pos P.small P.shift.le P.shift
  have hi := (trio_row_bounds P.pos P.small P.μ P.shift hv.1 (trio_initial_iff.mp hv).2).1
  apply (schur_exact_part h hv.1 hi).1.swap.congr
  filter_upwards with p
  rcases p with ⟨x,y⟩
  dsimp only [Function.comp_apply,Prod.swap,schurPart,trioContact]
  rw [div_one,mul_one,abs_of_nonneg (h.nonneg (y,x)),h.symm y x,mul_comm]

lemma trio_cross_test_bound (P : LabPoint) (hu : TrioInitial u) (hv : TrioInitial v)
    (hr : TrioBounded R v) :
    Integrable (trioCrossTest P u v) ∧
    ‖∫ p, trioCrossTest P u v p‖^2 ≤
      massNorm u * ((∫ x, incidentBall R x) * ∫ p, (1/(2*π^2))^2 * trioContact P v p) := by
  have hi := (trio_initial_iff.mp hu).2.mul_prod (incident_integrable R)
  have hj := (trio_contact_integrable P hv).const_mul ((1/(2*π^2))^2)
  rw [← mul_assoc,massNorm,← integral_prod_mul]
  apply integral_quadratic _ hi hj
  · filter_upwards with p
    have hh := trio_kernel_nonneg P.pos P.small P.shift.le P.shift p
    have ha := mul_nonneg (sq_nonneg ‖u p.1‖) (incident_nonneg R p.2)
    have hb : 0 ≤ (1/(2*π^2))^2*trioContact P v p := by unfold trioContact; positivity
    refine ⟨ha,hb,?_⟩
    by_cases hp : v p.2 = 0
    · simpa only [trioCrossTest,mixedPair,hp,map_zero,mul_zero,Complex.zero_re,norm_zero,
        zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using mul_nonneg ha hb
    rw [trioCrossTest,mixedPair,Real.norm_eq_abs,sq_abs,mul_pow,incident_one (hr _ hp),mul_one]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (u p.1 * conj (v p.2))) 2
    rw [sq_abs,norm_mul,Complex.norm_conj,mul_pow] at ht
    refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
    rw [physical_single_formula,trioContact,trioKernel]
    ring
  have := hu.1
  have := hv.1
  apply Measurable.aestronglyMeasurable
  unfold trioCrossTest mixedPair physicalSingle singleKernel singleSquare
  fun_prop

theorem trio_test_limit (P : LabPoint) {w : ℕ → Momentum → ℂ}
    (hw : ∀ n, TrioInitial (w n)) (hv : TrioInitial v) (hr : TrioBounded R v)
    (hl : Tendsto (fun n => massNorm (w n)) atTop (𝓝 0)) :
    Tendsto (fun n => trioTest P (w n) v) atTop (𝓝 0) := by
  have hd := sq_dom_zero (fun n => (trio_diag_test_bound P (hw n) hv hr).2) hl
  have he := sq_dom_zero (fun n => (trio_cross_test_bound P (hw n) hv hr).2) hl
  simpa only [trioTest,add_zero] using hd.add he

end
end Stability

