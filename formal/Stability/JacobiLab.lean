import Stability.JacobiSite

/-! Four laboratory variables in terms of a total momentum, two
internal spectators and the internal heavy contact momentum. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 800000

def labLift (a : ℝ) : Site × Momentum ≃ᵐ Site × Momentum where
  toFun q := (q.1,q.2+(a/2) • q.1.1)
  invFun q := (q.1,q.2-(a/2) • q.1.1)
  left_inv := by intro q; simp
  right_inv := by intro q; simp
  measurable_toFun := by
    change Measurable (fun q : Site × Momentum => (q.1,q.2+(a/2) • q.1.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : Site × Momentum => (q.1,q.2-(a/2) • q.1.1))
    fun_prop

lemma preserving_lab_lift (a : ℝ) : MeasurePreserving (labLift a) volume volume :=
  (MeasurePreserving.id (volume : Measure Site)).skew_product (g:=fun q (x : Momentum) => x+(a/2) • q.1)
    (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall (fun q => (measurePreserving_add_right volume ((a/2) • q.1)).map_eq))

def siteMirror : Site ≃ᵐ Site where
  toFun := siteSpecies
  invFun := siteSpecies
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := preserving_site_species.measurable
  measurable_invFun := preserving_site_species.measurable

abbrev LabFiber := Momentum × ExchangeDomain
def arrangeLab : LabFiber ≃ᵐ Site × Momentum :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodAssoc.symm).trans
    (MeasurableEquiv.prodAssoc.symm.trans (siteMirror.prodCongr (MeasurableEquiv.refl _)))

lemma preserving_arrange_lab : MeasurePreserving arrangeLab volume volume := by
  let m := (volume : Measure Momentum)
  have hi := MeasurePreserving.id m
  have h₁ := (measurePreserving_prodAssoc m m m).symm _
  have h₂ := (measurePreserving_prodAssoc m (m.prod m) m).symm _
  exact (preserving_site_species.prod hi).comp (h₂.comp (hi.prod h₁))

def centerLab (a : ℝ) : LabFiber ≃ᵐ Lab :=
  arrangeLab.trans ((labLift a).trans
    (((centerSite a).prodCongr (MeasurableEquiv.refl _)).trans labMap))

lemma preserving_center_lab (a : ℝ) : MeasurePreserving (centerLab a) volume volume :=
  preserving_lab_map.comp (((preserving_center_site a).prod (MeasurePreserving.id _)).comp
    ((preserving_lab_lift a).comp preserving_arrange_lab))

lemma center_lab_contact (a : ℝ) (K k p t : Momentum) :
    centerLab a (K,k,p,t) = labMap (centerSite a (K,p,k),t+(a/2) • K) := rfl

lemma center_lab_apply (a : ℝ) (K k p t : Momentum) :
    centerLab a (K,k,p,t) =
      ((t+(a/2) • K,p+(a/2) • K),(-(p+k+t)+((1-a)/2) • K,k+((1-a)/2) • K)) := by
  change ((_,_),((1/2:ℝ) • K-(p+k)-(t+(a/2) • K),_)) = _
  congr 2
  module

lemma center_contact_site (a : ℝ) (K k p t : Momentum) :
    site (centerLab a (K,k,p,t)) = centerSite a (K,p,k) :=
  lab_map_site _

lemma center_heavy_site (a : ℝ) (K k p t : Momentum) :
    site (heavySwap (centerLab a (K,k,p,t))) = centerSite a (K,t,k) := by
  rw [center_lab_apply,center_site_apply]
  simp only [site,heavySwap,Prod.map,Prod.swap,id]
  congr 1
  module

lemma center_double_site (a : ℝ) (K k p t : Momentum) :
    site (bothSwap (centerLab a (K,k,p,t))) = centerSite a (K,t,-(p+k+t)) := by
  rw [center_lab_apply,center_site_apply]
  simp only [site,bothSwap,heavySwap,lightSwap,Prod.map,Prod.swap,id]
  congr 1
  module

lemma kinetic_with_pair (P : LabPoint) (p k t : Momentum) :
    ‖t+P.a • (p+k)‖^2 + momentumDiagonal (1-P.a) p k^2 = kinetic P.a k p t := by
  rw [momentum_diagonal_sq (sub_pos.mpr P.small) (sub_lt_self _ P.pos)]
  unfold kinetic
  rw [add_comm k p]
  simp only [norm_add_sq_real,norm_smul,Real.norm_of_nonneg P.pos.le,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_comm t p,real_inner_comm t k,mul_pow]
  ring

theorem center_lab_energy (P : LabPoint) (K k p t : Momentum) :
    labEnergy P (centerLab P.a (K,k,p,t)) = kinetic P.a k p t + centerShift P K := by
  rw [center_lab_contact,contact_kinetic P (centerSite P.a (K,p,k)),center_D,
    internalD,Real.sq_sqrt (add_nonneg (sq_nonneg _) (center_shift_pos P K).le)]
  have he : t+(P.a/2) • K-P.a • (centerSite P.a (K,p,k)).1 = t+P.a • (p+k) := by
    rw [center_site_apply]
    dsimp only
    module
  rw [he,← add_assoc,kinetic_with_pair]

end
end Stability
