import Stability.FiberDomain

/-! Jacobi coordinates S = p+k and q = b p - (1-b)k. The relative
momentum of the complementary pair is based at -S. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 660000

def pairChange (b : ℝ) : Pair3 ≃ᵐ Pair3 where
  toFun q := (q.2+(1-b) • q.1,b • q.1-q.2)
  invFun p := (p.1+p.2,b • p.1-(1-b) • p.2)
  left_inv := by intro q; ext1 <;> dsimp <;> module
  right_inv := by intro p; ext1 <;> dsimp <;> module
  measurable_toFun := by
    change Measurable (fun q : Pair3 => (q.2+(1-b) • q.1,b • q.1-q.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Pair3 => (p.1+p.2,b • p.1-(1-b) • p.2))
    fun_prop

lemma pair_change_apply (b : ℝ) (S q : Momentum) :
    pairChange b (S,q) = (q+(1-b) • S,b • S-q) := rfl
lemma pair_change_symm (b : ℝ) (p k : Momentum) :
    (pairChange b).symm (p,k) = (p+k,b • p-(1-b) • k) := rfl

lemma preserving_pair_change (b : ℝ) : MeasurePreserving (pairChange b) volume volume := by
  let m := (volume : Measure Momentum)
  have hv := (MeasurePreserving.id m).skew_product (g:=fun S q => q+(1-b) • S)
    (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun S => (measurePreserving_add_right m ((1-b) • S)).map_eq)
  have hs : MeasurePreserving Prod.swap (m.prod m) (m.prod m) := Measure.measurePreserving_swap
  convert hs.comp ((measurePreserving_sub_prod m m).comp hv) using 1
  funext p
  rcases p with ⟨S,q⟩
  rw [pair_change_apply]
  simp only [Function.comp_apply,id_eq,Prod.swap]
  congr 1
  module

def doubleLift (b : ℝ) : Pair3 × Momentum ≃ᵐ Pair3 × Momentum where
  toFun q := (q.1,q.2-(1-b) • q.1.1)
  invFun q := (q.1,q.2+(1-b) • q.1.1)
  left_inv := by intro q; simp
  right_inv := by intro q; simp
  measurable_toFun := by
    change Measurable (fun q : Pair3 × Momentum => (q.1,q.2-(1-b) • q.1.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : Pair3 × Momentum => (q.1,q.2+(1-b) • q.1.1))
    fun_prop

lemma preserving_double_lift (b : ℝ) : MeasurePreserving (doubleLift b) volume volume :=
  (MeasurePreserving.id (volume : Measure Pair3)).skew_product
    (g:=fun q (y : Momentum) => y-(1-b) • q.1)
    (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall (fun q => (measurePreserving_sub_right volume ((1-b) • q.1)).map_eq))

def doubleChange (b : ℝ) : ExchangeDomain ≃ᵐ ExchangeDomain :=
  MeasurableEquiv.prodAssoc.symm.trans ((doubleLift b).trans
    ((((pairChange b).trans MeasurableEquiv.prodComm).prodCongr
      (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc))

lemma preserving_double_change (b : ℝ) : MeasurePreserving (doubleChange b) volume volume := by
  let m := (volume : Measure Momentum)
  have hs : MeasurePreserving Prod.swap (m.prod m) (m.prod m) := Measure.measurePreserving_swap
  have hp := (hs.comp (preserving_pair_change b)).prod (MeasurePreserving.id m)
  have hv := measurePreserving_prodAssoc m m m
  exact hv.comp (hp.comp ((preserving_double_lift b).comp (hv.symm _)))

lemma double_change_apply (b : ℝ) (S q v : Momentum) :
    doubleChange b (S,q,v) =
      (b • S-q,q+(1-b) • S,v-(1-b) • S) := rfl

def centerOmega (b σ : ℝ) (S : Momentum) := √(b*(1-b)*‖S‖^2+σ/2)
def pairCharge (b : ℝ) (u : Charge) : Charge := u ∘ pairChange b

lemma center_omega_even (b σ : ℝ) (S : Momentum) :
    centerOmega b σ (-S) = centerOmega b σ S := by rw [centerOmega,centerOmega,norm_neg]
lemma center_omega_measurable (b σ : ℝ) : Measurable (centerOmega b σ) := by
  unfold centerOmega; fun_prop

lemma center_omega_sq {b σ : ℝ} (hb : 0 < b) (ha : b < 1) (hs : 0 ≤ σ) (S : Momentum) :
    centerOmega b σ S ^ 2 = b*(1-b)*‖S‖^2+σ/2 := by
  have ht := sub_pos.mpr ha
  exact Real.sq_sqrt (by positivity)

lemma pair_charge_measurable (b : ℝ) {u : Pair3 → ℂ} (hu : Measurable u) :
    Measurable (pairCharge b u) := hu.comp (pairChange b).measurable

end
end Stability
