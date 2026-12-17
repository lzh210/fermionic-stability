import Stability.PairMap

/-! Energies and the double-exchange term in the new coordinates. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 780000

lemma com_relative_energy (b : ℝ) (S q : Momentum) :
    b*‖q+(1-b) • S‖^2 + (1-b)*‖b • S-q‖^2 = ‖q‖^2+b*(1-b)*‖S‖^2 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,real_inner_smul_left,real_inner_smul_right,real_inner_comm S q]
  ring

variable {b σ : ℝ}

theorem pair_change_D (hb : 0 < b) (ha : b < 1) (S q : Momentum) :
    homD b (pairChange b (S,q)) = pairDiagonal (centerOmega b 0 S) q := by
  have he : q+(1-b) • S+(b • S-q) = S := by module
  rw [homD,pair_change_apply,momentumDiagonal,pairDiagonal,center_omega_sq hb ha le_rfl]
  simp only [he,com_relative_energy]
  congr 1
  ring

theorem pair_change_shift (hb : 0 < b) (ha : b < 1) (hs : 0 ≤ σ) (S q : Momentum) :
    internalD b σ (pairChange b (S,q)) = pairDiagonal (centerOmega b σ S) q := by
  change √(homD b (pairChange b (S,q))^2+σ) = _
  rw [pair_change_D hb ha,pair_diagonal_sq,center_omega_sq hb ha le_rfl,
    pairDiagonal,center_omega_sq hb ha hs]
  congr 1
  ring

lemma pair_second_coordinates (b : ℝ) (S q v : Momentum) :
    (v-(1-b) • S,-(q+(1-b) • S+(b • S-q)+(v-(1-b) • S))) = pairChange b (-S,v) := by
  rw [pair_change_apply]
  congr 1 <;> module

lemma translated_double_kinetic (hb : 0 < b) (ha : b < 1) (hs : 0 ≤ σ) (S q v : Momentum) :
    kinetic (1-b) (b • S-q) (q+(1-b) • S) (v-(1-b) • S)+σ =
      ‖q‖^2+‖v‖^2+2*centerOmega b σ S^2 := by
  have he : b • S-q+(q+(1-b) • S)+(v-(1-b) • S) = -(b • (-S)-v) := by module
  have h₁ := com_relative_energy b S q
  have h₂ := com_relative_energy b (-S) v
  rw [norm_neg,smul_neg,← sub_eq_add_neg] at h₂
  rw [kinetic,sub_sub_cancel,he,norm_neg,center_omega_sq hb ha hs]
  linarith only [h₁,h₂]

theorem translated_double_joint (hb : 0 < b) (ha : b < 1) (hs : 0 ≤ σ)
    (u : Charge) (x : ExchangeDomain) :
    doubleJoint (1-b) σ u (doubleChange b x) =
      doubleExchange (centerOmega b σ) (pairCharge b u) x := by
  rcases x with ⟨S,q,v⟩
  simp only [double_change_apply,doubleJoint,translated_double_kinetic hb ha hs,
    pair_second_coordinates,doubleExchange,mixedPair,pairKernel,pairCharge,Function.comp_apply]
  rw [show (q+(1-b) • S,b • S-q) = pairChange b (S,q) from rfl]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma pair_density_integrable (hb : 0 < b) (ha : b < 1) {u : Pair3 → ℂ} (hu : BaseCharge b u) :
    Integrable (pairD (centerOmega b 0) (pairCharge b u)) := by
  apply ((preserving_pair_change b).integrable_comp_of_integrable hu.finite).congr
  filter_upwards with p
  rcases p with ⟨S,q⟩
  change homD b (pairChange b (S,q))*_ = _
  rw [pair_change_D hb ha]
  rfl

lemma double_integral_identity (hb : 0 < b) (ha : b < 1) (hs : 0 ≤ σ) (u : Charge) :
    doubleInternal (1-b) σ u =
      ∫ x, doubleExchange (centerOmega b σ) (pairCharge b u) x := by
  rw [doubleInternal,← (preserving_double_change b).integral_comp' (doubleJoint (1-b) σ u)]
  simp only [translated_double_joint hb ha hs]

end
end Stability
