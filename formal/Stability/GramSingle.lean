import Stability.GramOrder

/-! A positive Gaussian factorization of single exchange after reversing
one momentum. The Gaussian normalization cancels. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

abbrev Pair3 := Momentum × Momentum
def singleSquare (c : ℝ) (p : Pair3) :=
  ‖p.1‖^2+‖p.2‖^2-2*c*⟪p.1,p.2⟫
def singleKernel (c m : ℝ) (p : Pair3) :=
  1/(2*π^2*(singleSquare c p+m))

lemma single_square_lower {c : ℝ} (hc : 0 ≤ c) (p : Pair3) :
    (1-c)*(‖p.1‖^2+‖p.2‖^2) ≤ singleSquare c p := by
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm p.1 p.2)
  unfold singleSquare
  nlinarith [mul_le_mul_of_nonneg_left hh hc,mul_nonneg hc (sq_nonneg (‖p.1‖-‖p.2‖))]

lemma single_kernel_nonneg {c m : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hm : 0 ≤ m)
    (p : Pair3) : 0 ≤ singleKernel c m p := by
  have hp : 0 ≤ singleSquare c p :=
    (mul_nonneg (sub_nonneg.mpr hc') (by positivity)).trans (single_square_lower hc p)
  unfold singleKernel
  positivity

lemma single_kernel_symm (c m : ℝ) (x y : Momentum) :
    singleKernel c m (x,y) = singleKernel c m (y,x) := by
  simp only [singleKernel,singleSquare,real_inner_comm x y,add_comm (‖x‖^2) (‖y‖^2)]

def heatVector (c t : ℝ) (z x : Momentum) :=
  heat (2*c*‖z-x‖^2+(1-c)*‖x‖^2) t

lemma heat_vector_identity (c t : ℝ) (p : Pair3) (z : Momentum) :
    heatVector c t z p.1 * heatVector c t z p.2 =
      heat (singleSquare c p) t *
      heatPacket 0 ((1/2:ℝ) • (p.1+p.2)) (4*c*t) z := by
  simp only [heatVector,heat,heatPacket,← exp_add,singleSquare,norm_sub_sq_real,
    norm_smul,Real.norm_of_nonneg (show 0 ≤ (1/2:ℝ) by norm_num),
    mul_pow,norm_add_sq_real,real_inner_smul_right,inner_add_right]
  congr 1
  ring

theorem single_gaussian_positive {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    FormPositive volume (fun p => heat (singleSquare c p) t) := by
  have he : 0 < 4*c*t := by positivity
  let M := ∫ z, heatPacket 0 0 (4*c*t) z
  have hM : 0 < M := heat_integral_positive he
  let T := fun z (p : Pair3) => M⁻¹ * (heatVector c t z p.1 * heatVector c t z p.2)
  apply positive_mixture (τ:=volume) (T:=T)
  · unfold Function.uncurry T heatVector heat; fun_prop
  · filter_upwards with p
    dsimp only [T]
    simp_rw [heat_vector_identity]
    refine ⟨((heat_packet_integrable _ _ he).const_mul _).const_mul _,?_⟩
    rw [integral_const_mul,integral_const_mul,heat_packet_integral]
    change M⁻¹*(_*M) = _
    field_simp
  · filter_upwards with z p
    exact mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  exact Eventually.of_forall (fun z =>
    positive_mul (inv_nonneg.mpr hM.le) (positive_rank_one (heatVector c t z)))

lemma single_heat_positive {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    HeatPositive volume (singleSquare c) := by
  refine ⟨?_,?_,fun _ ht => single_gaussian_positive hc ht⟩
  · unfold singleSquare; fun_prop
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae momentum_ne_zero] with p hp
  exact (mul_pos (sub_pos.mpr hc') (by positivity)).trans_le (single_square_lower hc.le p)

lemma single_gram {c m : ℝ} (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) :
    FormPositive volume (singleKernel c m) := by
  have he : singleKernel c m = fun p => 1/(2*π^2)*(1/(singleSquare c p+m)) := by
    funext p
    simp only [singleKernel,one_div,mul_inv_rev]
    ring
  rw [he]
  exact positive_mul (by positivity) (heat_positive_inv
    (heat_positive_shift (single_heat_positive hc hc') hm))

theorem single_gram_order {c m s : ℝ} (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m)
    (hs : 0 ≤ s) : FormPositive volume
    (fun p => singleKernel c m p - singleKernel c (m+s) p) := by
  have h := positive_mul (show 0 ≤ 1/(2*π^2) by positivity)
    (heat_positive_diff (heat_positive_shift (single_heat_positive hc hc') hm) hs)
  convert h using 1
  funext p
  simp only [singleKernel,one_div,mul_inv_rev,add_assoc]
  ring

end
end Stability
