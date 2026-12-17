import Stability.RegularCore

/-! The literal product Sobolev weight for four particle momenta, and the product of the two species weights, give the same form closure and all the same lower bounds. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


def productWeight (p : Lab) :=
  (1+‖p.1.1‖^2)*(1+‖p.1.2‖^2)*(1+‖p.2.1‖^2)*(1+‖p.2.2‖^2)
def speciesWeight (p : Lab) :=
  (1+‖p.1.1‖^2+‖p.1.2‖^2)*(1+‖p.2.1‖^2+‖p.2.2‖^2)

structure RegularWeight (W : Lab → ℝ) : Prop where
  measurable : Measurable W
  lower : ∀ p, waveWeight p ≤ W p
  localBound : ∀ R : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ p, waveWeight p < R → W p ≤ K

lemma sector_weight_bounds (p : Lab) :
    waveWeight p ≤ speciesWeight p ∧ speciesWeight p ≤ productWeight p := by
  have he (x y : Momentum) : 1+‖x‖^2+‖y‖^2 ≤ (1+‖x‖^2)*(1+‖y‖^2) := by
    nlinarith only [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
  constructor
  · unfold waveWeight speciesWeight
    linarith only [mul_nonneg (by positivity : 0 ≤ ‖p.1.1‖^2+‖p.1.2‖^2)
      (by positivity : 0 ≤ ‖p.2.1‖^2+‖p.2.2‖^2)]
  unfold productWeight speciesWeight
  rw [mul_assoc _ (1+‖p.2.1‖^2)]
  exact mul_le_mul (he _ _) (he _ _) (by positivity) (by positivity)

lemma product_weight_bound (p : Lab) : productWeight p ≤ (waveWeight p)^4 := by
  rw [show (4:ℕ)=1+1+1+1 from rfl,pow_succ,pow_succ,pow_succ,pow_one]
  unfold productWeight waveWeight
  gcongr ?_ * ?_ * ?_ * ?_ <;> linarith [sq_nonneg ‖p.1.1‖,sq_nonneg ‖p.1.2‖,sq_nonneg ‖p.2.1‖,sq_nonneg ‖p.2.2‖]

lemma product_regular_weight : RegularWeight productWeight := by
  refine ⟨by unfold productWeight; fun_prop,fun p =>
    (sector_weight_bounds p).1.trans (sector_weight_bounds p).2,?_⟩
  intro R
  refine ⟨R^4,by positivity,fun p hp => (product_weight_bound p).trans ?_⟩
  exact pow_le_pow_left₀ (by unfold waveWeight; positivity) hp.le 4

lemma species_regular_weight : RegularWeight speciesWeight := by
  refine ⟨by unfold speciesWeight; fun_prop,fun p => (sector_weight_bounds p).1,?_⟩
  intro R
  obtain ⟨K,hk,hp⟩ := product_regular_weight.localBound R
  exact ⟨K,hk,fun p h => (sector_weight_bounds p).2.trans (hp _ h)⟩

structure MSWeighted (W : Lab → ℝ) (φ : Wave) (ξ : LabCharge) : Prop where
  fermionic : AEFermionic φ
  measurable : Measurable φ
  regular : Integrable (fun p => W p*‖φ p‖^2)
  charge : Initial ξ

variable {W : Lab → ℝ} {α : ℝ}

lemma weighted_to_ms (hw : RegularWeight W) (φ : Wave) (ξ : LabCharge)
    (h : MSWeighted W φ ξ) : MSDomain φ ξ := by
  refine ⟨h.fermionic,h.measurable,?_,h.charge⟩
  have hm : Measurable waveWeight := by unfold waveWeight; fun_prop
  apply h.regular.mono' (hm.mul (h.measurable.norm.pow_const 2)).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (by unfold waveWeight; positivity)]
  exact mul_le_mul_of_nonneg_right (hw.lower p) (sq_nonneg _)

lemma ms_cut_weighted (hw : RegularWeight W) (φ : Wave) (ξ : LabCharge)
    (h : MSDomain φ ξ) (hc : FourierCut φ) : MSWeighted W φ ξ := by
  obtain ⟨R,hr⟩ := hc
  obtain ⟨K,hk,he⟩ := hw.localBound R
  refine ⟨h.fermionic,h.measurable,?_,h.charge⟩
  apply ((wave_L2 h.measurable h.regular).const_mul K).mono'
    (hw.measurable.mul (h.measurable.norm.pow_const 2)).aestronglyMeasurable
  filter_upwards with p
  by_cases hp : waveWeight p < R
  · have h₀ : 0 ≤ W p := (show 0 ≤ waveWeight p by unfold waveWeight; positivity).trans (hw.lower p)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (he _ hp) (sq_nonneg _)
  simp [hr _ (le_of_not_gt hp)]

theorem ms_weighted_bound (hw : RegularWeight W) (Q : MSPoint) (γ b : ℝ) :
    (∀ φ ξ, MSWeighted W φ ξ → b*massNorm (msWave Q φ ξ) ≤ msForm Q γ φ ξ) ↔
      MSBound Q γ b :=
  ms_core_bound Q γ b (ms_cut_weighted hw) (weighted_to_ms hw)

theorem ms_weighted_threshold (h : CriticalRatio α) (hw : RegularWeight W) (Q : MSPoint) (γ : ℝ) :
    MSRestricted Q γ (MSWeighted W) ↔ Q.m ∈ Icc (1/α) α :=
  ms_restricted_iff h Q γ (fun _ hi => ⟨(ms_pure_domain hi).fermionic,
    measurable_zero,by simp,hi⟩) (weighted_to_ms hw)

theorem ms_weighted_closed_iff (hw : RegularWeight W) (Q : MSPoint) (γ : ℝ)
    (h : Stable (msLab Q) (msCoupling Q γ)) (x : FermionSpace) (e : ℝ) :
    ClosedEnergy (msLab Q) (msCoupling Q γ) x e ↔
    SubsetLimit (particleCore h) (MSClass Q (MSWeighted W)) x
      (e+controlShift (msCoupling Q γ)*‖x‖^2) :=
  ms_core_closed_iff h (ms_cut_weighted hw) (weighted_to_ms hw) x e

end
end Stability

