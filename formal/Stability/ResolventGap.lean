import Stability.Heat

/-! A finite concavity difference in three dimensions. The gap between
three shifted free resolvents can be integrated exactly even when the
individual differences are not absolutely integrable. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 900000

lemma prod_nonneg_ae_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X → Y → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ f x y)
    (hi : ∀ᵐ x ∂μ, Integrable (f x) ν)
    (hg : Integrable (fun x => ∫ y, f x y ∂ν) μ) :
    Integrable (Function.uncurry f) (μ.prod ν) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨hi,hg.congr ?_⟩
  filter_upwards [hn] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg hy]

def resGap (θ A B C : ℝ) (h k m p : Momentum) :=
  affineGap θ (1/(‖p-h‖^2+A^2)) (1/(‖p-k‖^2+B^2)) (1/(‖p-m‖^2+C^2))

def heatGap (θ A B C : ℝ) (h k m p : Momentum) (t : ℝ) :=
  affineGap θ (heatPacket A h t p) (heatPacket B k t p) (heatPacket C m t p)

variable {A B C θ : ℝ}

lemma centered_resolvent_gap (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (θ : ℝ) :
    Integrable (resGap θ A B C 0 0 0) ∧
    (∫ p, resGap θ A B C 0 0 0 p) = 2*π^2*(C-(θ*A+(1-θ)*B)) := by
  obtain ⟨hi,ha⟩ := resolvent_difference hA.le hC
  obtain ⟨hj,hb⟩ := resolvent_difference hB.le hC
  have he : resGap θ A B C 0 0 0 = fun p : Momentum =>
      θ*(1/(‖p‖^2+A^2)-1/(‖p‖^2+C^2))+(1-θ)*(1/(‖p‖^2+B^2)-1/(‖p‖^2+C^2)) := by
    funext p
    simp only [resGap,sub_zero,affineGap]
    ring
  rw [he]
  refine ⟨(hi.const_mul θ).add (hj.const_mul (1-θ)),?_⟩
  rw [integral_add (hi.const_mul θ) (hj.const_mul (1-θ)),integral_const_mul,integral_const_mul,
    ha,hb]
  ring

lemma heat_gap_time (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (θ : ℝ)
    (h k m p : Momentum) :
    Integrable (heatGap θ A B C h k m p) timeMeasure ∧
    (∫ t, heatGap θ A B C h k m p t ∂timeMeasure) = resGap θ A B C h k m p :=
  laplace_gap (x:=‖p-h‖^2+A^2) (y:=‖p-k‖^2+B^2) (z:=‖p-m‖^2+C^2)
    (by positivity) (by positivity) (by positivity) θ

lemma heat_gap_momentum (θ A B C : ℝ) (h k m : Momentum) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p => heatGap θ A B C h k m p t) ∧
    (∫ p, heatGap θ A B C h k m p t) = ∫ p, heatGap θ A B C 0 0 0 p t := by
  have h₁ := affine_gap_integral (heat_packet_integrable A h ht)
    (heat_packet_integrable B k ht) (heat_packet_integrable C m ht) θ
  have h₂ := affine_gap_integral (heat_origin_integrable A ht)
    (heat_origin_integrable B ht) (heat_origin_integrable C ht) θ
  refine ⟨h₁.1,?_⟩
  unfold heatGap
  rw [h₁.2,h₂.2,heat_packet_integral A t h,heat_packet_integral B t k,heat_packet_integral C t m]

lemma centered_heat_gap_integrable (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hc : θ*A^2 + (1-θ)*B^2 ≤ C^2) :
    Integrable (Function.uncurry (heatGap θ A B C 0 0 0)) (volume.prod timeMeasure) := by
  apply prod_nonneg_ae_integrable
  · unfold Function.uncurry heatGap affineGap heatPacket heat
    fun_prop
  · filter_upwards with p
    filter_upwards [time_positive] with t ht
    exact heat_jensen (x:=‖p-0‖^2+A^2) (y:=‖p-0‖^2+B^2) (z:=‖p-0‖^2+C^2)
      hθ (by linarith) ht.le
  · exact Eventually.of_forall fun p => (heat_gap_time hA hB hC θ 0 0 0 p).1
  simp_rw [fun p => (heat_gap_time hA hB hC θ 0 0 0 p).2]
  exact (centered_resolvent_gap hA hB hC θ).1

theorem shifted_resolvent_gap (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hθ : θ ∈ Icc (0:ℝ) 1) (h k m : Momentum)
    (he : ∀ p : Momentum, θ*(‖p-h‖^2+A^2) + (1-θ)*(‖p-k‖^2+B^2) ≤ ‖p-m‖^2+C^2) :
    Integrable (resGap θ A B C h k m) ∧
    (∫ p, resGap θ A B C h k m p) = 2*π^2*(C-(θ*A+(1-θ)*B)) := by
  have hc : θ*A^2 + (1-θ)*B^2 ≤ C^2 := by
    have hh := he m
    simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
    linarith [mul_nonneg hθ.1 (sq_nonneg ‖m-h‖),
      mul_nonneg (sub_nonneg.mpr hθ.2) (sq_nonneg ‖m-k‖)]
  have hf := centered_heat_gap_integrable hA hB hC hθ hc
  have hi : Integrable (Function.uncurry (fun t p => heatGap θ A B C h k m p t))
      (timeMeasure.prod volume) := by
    apply prod_nonneg_integrable
    · unfold Function.uncurry heatGap affineGap heatPacket heat
      fun_prop
    · filter_upwards [time_positive] with t ht
      exact fun p => heat_jensen hθ (he p) ht.le
    · exact time_positive.mono fun _ ht => (heat_gap_momentum θ A B C h k m ht).1
    apply hf.integral_prod_right.congr
    filter_upwards [time_positive] with t ht
    exact (heat_gap_momentum θ A B C h k m ht).2.symm
  have hg : Integrable (Function.uncurry (heatGap θ A B C h k m)) (volume.prod timeMeasure) :=
    hi.swap
  constructor
  · apply hg.integral_prod_left.congr
    exact Eventually.of_forall fun p => (heat_gap_time hA hB hC θ h k m p).2
  rw [← (centered_resolvent_gap hA hB hC θ).2]
  simp_rw [← fun p => (heat_gap_time hA hB hC θ h k m p).2,
    ← fun p => (heat_gap_time hA hB hC θ 0 0 0 p).2]
  rw [integral_integral_swap hg,integral_integral_swap hf]
  apply integral_congr_ae
  exact time_positive.mono fun _ ht => (heat_gap_momentum θ A B C h k m ht).2

end
end Stability
