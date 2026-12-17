import Stability.DoubleExchange
import Stability.LightForm

/-! Reflected fibers and the double-exchange identity. The common
momentum S is reversed in the second charge. No parity condition is
imposed. The offset may vanish. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 900000

def pairedAverage (f : Momentum × Momentum → ℝ) (S : Momentum) :=
  ((∫ x, f (S,x))+(∫ x, f (-S,x)))/2

lemma paired_average_integral {f : Momentum × Momentum → ℝ} (hi : Integrable f) :
    Integrable (pairedAverage f) ∧ (∫ S, pairedAverage f S) = ∫ p, f p := by
  rw [Measure.volume_eq_prod] at hi ⊢
  have hh := hi.integral_prod_left
  refine ⟨(hh.add hh.comp_neg).div_const _,?_⟩
  unfold pairedAverage
  rw [integral_div,integral_add hh hh.comp_neg,integral_neg_eq_self (fun S => ∫ x, f (S,x)),
    integral_prod _ hi]
  ring

lemma pair_fubini {d e : Momentum × Momentum → ℝ} {m r : ExchangeDomain → ℝ}
    (hd : Integrable d) (he : Integrable e) (hm : Measurable m) (hr : Measurable r)
    (hn : ∀ p, 0 ≤ r p)
    (h : ∀ᵐ S, Integrable (fun p => m (S,p)) ∧
        (∫ p, ‖m (S,p)‖) ≤ pairedAverage d S ∧ Integrable (fun p => r (S,p)) ∧
        pairedAverage d S - (∫ p, m (S,p)) = pairedAverage e S + (∫ p, r (S,p))) :
    Integrable m ∧ Integrable r ∧
    (∫ p, d p) - (∫ p, m p) = (∫ p, e p) + (∫ p, r p) := by
  obtain ⟨hi,hd'⟩ := paired_average_integral hd
  obtain ⟨hj,he'⟩ := paired_average_integral he
  have hM : Integrable m (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨h.mono fun _ hx => hx.1,hi.mono' ?_ ?_⟩
    · exact (hm.norm.aestronglyMeasurable (μ:=volume.prod volume)).integral_prod_right'
    filter_upwards [h] with S hS
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hS.2.1
  have hI := hM.integral_prod_left
  have ha : (fun S => pairedAverage d S - (∫ p, m (S,p)) - pairedAverage e S) =ᵐ[volume]
      fun S => ∫ p, r (S,p) := by
    filter_upwards [h] with S hS
    rw [hS.2.2.2,add_sub_cancel_left]
  have hR : Integrable r (volume.prod volume) :=
    prod_nonneg_integrable (f := fun S p => r (S,p)) hr
      (Eventually.of_forall fun S p => hn (S,p)) (h.mono fun _ hx => hx.2.2.1)
      (((hi.sub hI).sub hj).congr ha)
  rw [Measure.volume_eq_prod Momentum (Momentum × Momentum)]
  refine ⟨hM,hR,?_⟩
  rw [integral_prod _ hM,integral_prod _ hR,← integral_congr_ae ha,
    integral_sub (f:=fun S => pairedAverage d S - ∫ p, m (S,p)) (hi.sub hI) hj,integral_sub hi hI,hd',he']
  ring

def pairD (ω : Momentum → ℝ) (u : Charge) (p : Momentum × Momentum) :=
  pairDensity (ω p.1) (fun x => u (p.1,x)) p.2

def pairOmega (ω : Momentum → ℝ) (u : Charge) (p : Momentum × Momentum) :=
  omegaDensity (ω p.1) (fun x => u (p.1,x)) p.2

def doubleExchange (ω : Momentum → ℝ) (u : Charge) (p : ExchangeDomain) :=
  mixedPair (pairKernel (ω p.1)) (fun x => u (p.1,x)) (fun x => u (-p.1,x)) p.2

def pairDifference (ω : Momentum → ℝ) (u : Charge) (p : ExchangeDomain) :=
  schurRemainder (pairKernel (ω p.1)) (pairWeight (ω p.1))
    (fun x => u (p.1,x)) (fun x => u (-p.1,x)) p.2

lemma pair_omega_integrable {ω : Momentum → ℝ} (hw : Measurable ω) (hn : ∀ S, 0 ≤ ω S)
    {u : Momentum × Momentum → ℂ} (hu : Measurable u) (hi : Integrable (pairD ω u)) :
    Integrable (pairOmega ω u) := by
  apply hi.mono'
  · apply Measurable.aestronglyMeasurable
    unfold pairOmega omegaDensity
    fun_prop
  filter_upwards with p
  have := hn p.1
  dsimp only [pairOmega,omegaDensity,pairD,pairDensity]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ω p.1*‖u (p.1,p.2)‖^2)]
  exact mul_le_mul_of_nonneg_right (pair_diagonal_lower _ _) (sq_nonneg _)

theorem double_exchange_identity {ω : Momentum → ℝ} (hw : Measurable ω)
    (hn : ∀ S, 0 ≤ ω S) (hs : ∀ S, ω (-S) = ω S)
    {u : Momentum × Momentum → ℂ} (hu : Measurable u) (hi : Integrable (pairD ω u)) :
    Integrable (doubleExchange ω u) ∧ Integrable (pairDifference ω u) ∧
    (∫ p, pairD ω u p) - (∫ p, doubleExchange ω u p) =
      (∫ p, pairOmega ω u p) + (∫ p, pairDifference ω u p) := by
  apply pair_fubini hi (pair_omega_integrable hw hn hu hi)
  · unfold doubleExchange mixedPair pairKernel
    fun_prop
  · unfold pairDifference schurRemainder mixedCost pairWeight pairKernel
    fun_prop
  · exact fun p => pair_remainder_nonneg _ _ _ _
  rw [Measure.volume_eq_prod] at hi
  have hf := hi.prod_right_ae
  filter_upwards [hf,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hf]
      with S hS hT
  dsimp only [pairedAverage,pairD,pairOmega,doubleExchange,pairDifference] at hT ⊢
  simp only [hs] at hT ⊢
  have ha : Measurable (fun x => u (S,x)) := by fun_prop
  have hb : Measurable (fun x => u (-S,x)) := by fun_prop
  have hI := pair_mixed_bound (hn S) ha hb hS hT
  have hJ := pair_square (hn S) ha hb hS hT
  exact ⟨hI.1,hI.2,hJ.2⟩

theorem double_exchange_lower {ω : Momentum → ℝ} (hw : Measurable ω)
    (hn : ∀ S, 0 ≤ ω S) (hs : ∀ S, ω (-S) = ω S)
    {u : Momentum × Momentum → ℂ} (hu : Measurable u) (hi : Integrable (pairD ω u)) :
    (∫ p, pairOmega ω u p) ≤ (∫ p, pairD ω u p) - (∫ p, doubleExchange ω u p) := by
  rw [(double_exchange_identity hw hn hs hu hi).2.2]
  exact le_add_of_nonneg_right (integral_nonneg fun p => pair_remainder_nonneg _ _ _ _)

end
end Stability
