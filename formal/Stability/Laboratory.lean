import Stability.ResolventGap
import Mathlib.MeasureTheory.Group.Prod

/-! Laboratory momenta. Like species are grouped together. Contact
coordinates have the pair momentum first, followed by the two spectators.
The last free variable is the heavy momentum of the contact pair. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

abbrev Lab := (Momentum × Momentum) × (Momentum × Momentum)
abbrev Site := Momentum × (Momentum × Momentum)
abbrev LabCharge := Site → ℂ

def site (x : Lab) : Site := (x.1.1+x.2.1,(x.1.2,x.2.2))
def heavySwap : Lab → Lab := Prod.map Prod.swap id
def lightSwap : Lab → Lab := Prod.map id Prod.swap
def bothSwap (x : Lab) := heavySwap (lightSwap x)
def exchangeSpecies (x : Lab) := x.swap
def siteSpecies (q : Site) : Site := (q.1,q.2.swap)

def contacts (u : LabCharge) (x : Lab) :=
  u (site x) - u (site (heavySwap x)) - u (site (lightSwap x)) + u (site (bothSwap x))

def labMap : Site × Momentum ≃ᵐ Lab where
  toFun x := ((x.2,x.1.2.1),(x.1.1-x.2,x.1.2.2))
  invFun x := (site x,x.1.1)
  left_inv := by intro x; simp [site]
  right_inv := by intro x; simp [site]
  measurable_toFun := by
    change Measurable (fun x : Site × Momentum => ((x.2,x.1.2.1),(x.1.1-x.2,x.1.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : Lab => (site x,x.1.1))
    unfold site; fun_prop

@[simp] lemma lab_map_site (x : Site × Momentum) : site (labMap x) = x.1 := by
  change (x.2+(x.1.1-x.2), (x.1.2.1,x.1.2.2)) = x.1
  simp

lemma preserving_cross_pairs :
    MeasurePreserving (fun x : Lab => ((x.1.1,x.2.1),(x.1.2,x.2.2))) volume volume := by
  let m : Measure Momentum := volume
  let h := measurePreserving_prodAssoc m m (m.prod m)
  let g := measurePreserving_prodAssoc m m m
  let r := MeasurePreserving.id m
  have q : MeasurePreserving Prod.swap (m.prod m) (m.prod m) :=
    Measure.measurePreserving_swap
  have a := g.comp ((q.prod r).comp (g.symm _))
  exact (h.symm _).comp ((r.prod a).comp h)

lemma preserving_lab_map : MeasurePreserving labMap volume volume := by
  let m : Measure Momentum := volume
  let n := m.prod m
  have hs : MeasurePreserving Prod.swap ((m.prod n).prod m) (m.prod (m.prod n)) :=
    Measure.measurePreserving_swap
  have ha := (measurePreserving_prodAssoc m m n).symm _
  have hb := (measurePreserving_prod_sub m m).prod (MeasurePreserving.id n)
  exact preserving_cross_pairs.comp (hb.comp (ha.comp hs))

lemma preserving_heavy : MeasurePreserving heavySwap volume volume :=
  Measure.measurePreserving_swap.prod (MeasurePreserving.id _)

lemma preserving_light : MeasurePreserving lightSwap volume volume :=
  (MeasurePreserving.id _).prod Measure.measurePreserving_swap

lemma preserving_both : MeasurePreserving bothSwap volume volume :=
  preserving_heavy.comp preserving_light

lemma preserving_species : MeasurePreserving exchangeSpecies volume volume :=
  Measure.measurePreserving_swap

lemma preserving_site_species : MeasurePreserving siteSpecies volume volume :=
  (MeasurePreserving.id _).prod Measure.measurePreserving_swap

lemma involution_embedding {X : Type*} [MeasurableSpace X] {f : X → X}
    (hm : Measurable f) (h : Function.Involutive f) : MeasurableEmbedding f :=
  MeasurableEmbedding.of_measurable_inverse hm
    (by rw [h.surjective.range_eq]; exact MeasurableSet.univ) hm h

lemma map_heavy_embedding : MeasurableEmbedding heavySwap :=
  involution_embedding preserving_heavy.measurable fun _ => rfl

lemma map_light_embedding : MeasurableEmbedding lightSwap :=
  involution_embedding preserving_light.measurable fun _ => rfl

lemma map_both_embedding : MeasurableEmbedding bothSwap :=
  involution_embedding preserving_both.measurable fun _ => rfl

structure LabPoint where
  a : ℝ
  μ : ℝ
  pos : 0 < a
  small : a < 1
  shift : 0 < μ

def labEnergy (P : LabPoint) (x : Lab) :=
  (1-P.a)*(‖x.1.1‖^2+‖x.1.2‖^2)+P.a*(‖x.2.1‖^2+‖x.2.2‖^2)+P.μ

def labD (P : LabPoint) (q : Site) :=
  √(P.a*(1-P.a)*‖q.1‖^2+(1-P.a)*‖q.2.1‖^2+P.a*‖q.2.2‖^2+P.μ)

def labDiag (P : LabPoint) (u : LabCharge) (q : Site) :=
  labD P q*‖u q‖^2

def labCross (P : LabPoint) (u : LabCharge) (x : Lab) :=
  1/labEnergy P x * (conj (u (site x)) *
    (u (site (heavySwap x)) + u (site (lightSwap x)) - u (site (bothSwap x)))).re

def labT (P : LabPoint) (u : LabCharge) :=
  (∫ q, labDiag P u q) + 1/(2*π^2)*(∫ x, labCross P u x)

lemma lab_energy_positive (P : LabPoint) (x : Lab) : 0 < labEnergy P x := by
  have := P.pos
  have := sub_pos.mpr P.small
  have := P.shift
  unfold labEnergy
  positivity

lemma lab_D_sq (P : LabPoint) (q : Site) :
    (labD P q)^2 = P.a*(1-P.a)*‖q.1‖^2+(1-P.a)*‖q.2.1‖^2+P.a*‖q.2.2‖^2+P.μ := by
  have := P.pos
  have := sub_pos.mpr P.small
  have := P.shift
  exact Real.sq_sqrt (by positivity)

lemma lab_D_positive (P : LabPoint) (q : Site) : 0 < labD P q := by
  have := P.pos
  have := sub_pos.mpr P.small
  have := P.shift
  unfold labD
  positivity

lemma contact_kinetic (P : LabPoint) (q : Site) (p : Momentum) :
    labEnergy P (labMap (q,p)) = ‖p-P.a • q.1‖^2 + (labD P q)^2 := by
  rw [lab_D_sq]
  change (1-P.a)*(‖p‖^2+‖q.2.1‖^2) + P.a*(‖q.1-p‖^2+‖q.2.2‖^2) + P.μ = _
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg P.pos.le,real_inner_comm q.1 p]
  ring

lemma lab_heavy (P : LabPoint) (x : Lab) : labEnergy P (heavySwap x) = labEnergy P x := by
  simp only [labEnergy,heavySwap,Prod.map,Prod.swap,id,add_comm (‖x.1.2‖^2) (‖x.1.1‖^2)]

lemma lab_light (P : LabPoint) (x : Lab) : labEnergy P (lightSwap x) = labEnergy P x := by
  simp only [labEnergy,lightSwap,Prod.map,Prod.swap,id,add_comm (‖x.2.2‖^2) (‖x.2.1‖^2)]

lemma lab_both (P : LabPoint) (x : Lab) : labEnergy P (bothSwap x) = labEnergy P x :=
  (lab_heavy P _).trans (lab_light P x)

end
end Stability
