import Stability.LabExchange
import Stability.PairForm

/-! Center-of-mass coordinates for the laboratory charge. The total
momentum is K. The two internal spectator momenta are p and k. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 750000

def centerBoost (a : ℝ) (K : Momentum) : Momentum × Momentum :=
  ((a/2) • K,((1-a)/2) • K)

def totalSite (q : Site) := q.1 + q.2.1 + q.2.2

def centerSite (a : ℝ) : Site ≃ᵐ Site where
  toFun q := ((1/2:ℝ) • q.1-(q.2.1+q.2.2), q.2+centerBoost a q.1)
  invFun q := (totalSite q,q.2-centerBoost a (totalSite q))
  left_inv := by
    intro q
    have he : totalSite ((1/2:ℝ) • q.1-(q.2.1+q.2.2), q.2+centerBoost a q.1) = q.1 := by
      simp only [totalSite,Prod.fst_add,Prod.snd_add,centerBoost]
      module
    dsimp only
    rw [he,add_sub_cancel_right]
  right_inv := by
    intro q
    dsimp only
    rw [sub_add_cancel]
    congr 1
    simp only [totalSite,Prod.fst_sub,Prod.snd_sub,centerBoost]
    module
  measurable_toFun := by
    change Measurable (fun q : Site => ((1/2:ℝ) • q.1-(q.2.1+q.2.2),q.2+centerBoost a q.1))
    unfold centerBoost; fun_prop
  measurable_invFun := by
    change Measurable (fun q : Site => (totalSite q,q.2-centerBoost a (totalSite q)))
    unfold totalSite centerBoost; fun_prop

lemma center_site_apply (a : ℝ) (K p k : Momentum) :
    centerSite a (K,p,k) =
      ((1/2:ℝ) • K-(p+k),p+(a/2) • K,k+((1-a)/2) • K) := rfl

lemma site_conservation :
    MeasurePreserving (fun q : Site => (q.1-(q.2.1+q.2.2),q.2)) volume volume := by
  let m := (volume : Measure Momentum)
  let n := m.prod m
  have hs : MeasurePreserving Prod.swap (m.prod n) (n.prod m) := Measure.measurePreserving_swap
  have ht : MeasurePreserving Prod.swap (n.prod m) (m.prod n) := Measure.measurePreserving_swap
  have hv := (MeasurePreserving.id n).skew_product (g:=fun p x => x-(p.1+p.2))
    (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun p => (measurePreserving_sub_right m (p.1+p.2)).map_eq)
  exact ht.comp (hv.comp hs)

lemma preserving_center_site (a : ℝ) : MeasurePreserving (centerSite a) volume volume := by
  let m := (volume : Measure Momentum)
  have hv := (MeasurePreserving.id m).skew_product (g:=fun K p => p+centerBoost a K)
    (by unfold Function.uncurry centerBoost; fun_prop)
    (Eventually.of_forall fun K =>
      ((measurePreserving_add_right m ((a/2) • K)).prod
        (measurePreserving_add_right m (((1-a)/2) • K))).map_eq)
  convert site_conservation.comp hv using 1
  funext q
  rcases q with ⟨K,p,k⟩
  simp only [Function.comp_apply,id_eq,center_site_apply,Prod.fst_add,Prod.snd_add,centerBoost]
  congr 1
  module

lemma center_site_flip (a : ℝ) (K p k : Momentum) :
    siteSpecies (centerSite (1-a) (K,p,k)) = centerSite a (K,k,p) := by
  simp only [center_site_apply,siteSpecies,Prod.swap,sub_sub_cancel,add_comm p k]

def centerShift (P : LabPoint) (K : Momentum) :=
  P.μ + P.a*(1-P.a)/2*‖K‖^2

def internalD (b σ : ℝ) (q : Momentum × Momentum) := √(momentumDiagonal b q.1 q.2 ^ 2+σ)
def centerCharge (a : ℝ) (u : LabCharge) (K : Momentum) (q : Momentum × Momentum) :=
  u (centerSite a (K,q))

lemma center_shift_ge (P : LabPoint) (K : Momentum) : P.μ ≤ centerShift P K := by
  have := P.pos
  have := sub_pos.mpr P.small
  exact le_add_of_nonneg_right (by positivity)

lemma center_shift_pos (P : LabPoint) (K : Momentum) : 0 < centerShift P K :=
  P.shift.trans_le (center_shift_ge P K)

lemma center_shift_reciprocal (P : LabPoint) (K : Momentum) :
    centerShift (reciprocal P) K = centerShift P K := by
  dsimp only [centerShift,reciprocal]
  ring

theorem center_D (P : LabPoint) (K p k : Momentum) :
    labD P (centerSite P.a (K,p,k)) = internalD (1-P.a) (centerShift P K) (p,k) := by
  have ha := P.pos
  have hb := sub_pos.mpr P.small
  have hh : 1-P.a < 1 := sub_lt_self _ ha
  rw [labD,center_site_apply,internalD,momentum_diagonal_sq hb hh]
  congr 1
  simp only [centerShift,norm_sub_sq_real,norm_add_sq_real,norm_smul,
    real_inner_smul_left,real_inner_smul_right,inner_add_right,
    Real.norm_eq_abs,sq_abs,mul_pow,real_inner_comm p K,real_inner_comm k K]
  ring

end
end Stability
