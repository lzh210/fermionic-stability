import Stability.GapInverse

/-! The pair operator is invariant under exchanging the two species.
The relative momentum changes sign. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

lemma pair_swap_charge (b : ℝ) (u : Charge) (S x : Momentum) :
    pairCharge (1-b) (u ∘ Prod.swap) (S,x) = pairCharge b u (S,-x) := by
  simp only [pairCharge,Function.comp_apply,pair_change_apply,Prod.swap,sub_sub_cancel]
  congr 2 <;> module

lemma pair_swap_sym (b : ℝ) (u : Charge) (S : Momentum) :
    pairSym (1-b) (u ∘ Prod.swap) S = fun x => pairSym b u S (-x) := by
  funext x
  simp only [pairSym,evenPair,atCenter,halfSum,pair_swap_charge]

lemma omega_swap (b σ : ℝ) (S : Momentum) : centerOmega (1-b) σ S = centerOmega b σ S := by
  rw [centerOmega,sub_sub_cancel,mul_comm (1-b),centerOmega]

lemma omega_flip (b : ℝ) (p : Pair3) : internalOmega (1-b) p.swap = internalOmega b p := by
  rw [internalOmega,internalOmega,omega_swap]
  exact congrArg (centerOmega b 0) (add_comm p.2 p.1)

lemma pair_action_negative (ω : ℝ) (u : Momentum → ℂ) (x : Momentum) :
    pairOut ω (fun y => u (-y)) x = pairOut ω u (-x) := by
  unfold pairOut action
  rw [← integral_neg_eq_self (fun y => pairKernel ω (x,y) • u (-y))]
  simp only [neg_neg,pairKernel,norm_neg,pairDiagonal]

lemma response_swap (b : ℝ) (u : Charge) :
    response (1-b) (u ∘ Prod.swap) = response b u ∘ Prod.swap := by
  funext p
  rcases p with ⟨p,k⟩
  simp only [response,Function.comp_apply,pair_change_symm,pairResponse,
    pair_swap_sym,omega_swap,sub_sub_cancel,pair_action_negative,neg_sub,Prod.swap]
  rw [add_comm p k]

lemma pair_form_negative (ω : ℝ) (u : Momentum → ℂ) :
    formValue volume (pairKernel ω) (fun y => u (-y)) = formValue volume (pairKernel ω) u := by
  have h := inversion3.toHomeomorph.measurableEmbedding
  have hp := inversion3.measurePreserving.prod inversion3.measurePreserving
  rw [formValue,← hp.integral_comp (h.prodMap h)]
  simp only [Prod.map,formValue,kernelForm,pairKernel,inversion_apply,
    neg_neg,norm_neg]

lemma adverse_pair_flip (b : ℝ) (u : Charge) :
    adversePair (1-b) (u ∘ Prod.swap) = adversePair b u := by
  apply integral_congr_ae
  filter_upwards with S
  change formValue volume (pairKernel (centerOmega (1-b) 0 S)) (pairSym (1-b) (u ∘ Prod.swap) S) = _
  rw [omega_swap,pair_swap_sym,pair_form_negative]
  rfl

lemma homogeneous_cost_flip (b : ℝ) (u : Charge) :
    cost6 (homD (1-b)) (u ∘ Prod.swap) = cost6 (homD b) u := by
  have he : homD (1-b) = homD b ∘ Prod.swap := by
    funext p
    exact homD_flip b p.swap
  rw [he,cost6_flip]

lemma variance_flip (b : ℝ) (u : Charge) :
    variance6 (1-b) (u ∘ Prod.swap) = variance6 b u := by
  rw [variance6,adverse_pair_flip,response_swap,homogeneous_cost_flip]
  rfl

end
end Stability
