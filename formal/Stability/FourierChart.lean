import Stability.PositionSpec
import Stability.FourierUnits

/-! Flatten tuples of three-dimensional particles using a measure-preserving coordinate map. The physical pairing is the sum of the Euclidean pairings. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

variable {D E : Type} [MeasureSpace D] [MeasureSpace E]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {d : D → D → ℝ} {e : E → E → ℝ}


abbrev AxisSpace (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

structure PhysicalChart (D ι : Type) [MeasureSpace D] [Fintype ι] (d : D → D → ℝ) where
  coords : AxisSpace ι ≃ᵐ D
  volume_eq : MeasurePreserving coords
  pairing : ∀ x y, d (coords x) (coords y)=inner ℝ x y

def singleChart : PhysicalChart Contact.V (Fin 3) (fun x p => inner ℝ x p) :=
  ⟨MeasurableEquiv.refl _,MeasurePreserving.id volume,fun _ _ => rfl⟩

def splitAxes (ι κ : Type) [Fintype ι] [Fintype κ] :
    AxisSpace (ι ⊕ κ) ≃ᵐ (AxisSpace ι × AxisSpace κ) :=
  (EuclideanSpace.measurableEquiv (ι ⊕ κ)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).trans
      ((EuclideanSpace.measurableEquiv ι).symm.prodCongr (EuclideanSpace.measurableEquiv κ).symm))

lemma split_axes_volume : MeasurePreserving (splitAxes ι κ) :=
  ((EuclideanSpace.volume_preserving_measurableEquiv ι).symm.prod
    (EuclideanSpace.volume_preserving_measurableEquiv κ).symm).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)) |>.comp
        (EuclideanSpace.volume_preserving_measurableEquiv (ι ⊕ κ))

lemma split_axes_pair (x y : AxisSpace (ι ⊕ κ)) :
    inner ℝ (splitAxes ι κ x).1 (splitAxes ι κ y).1 +
    inner ℝ (splitAxes ι κ x).2 (splitAxes ι κ y).2 = inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_sum_type]
  rfl

def pairChart (A : PhysicalChart D ι d) (B : PhysicalChart E κ e) :
    PhysicalChart (D × E) (ι ⊕ κ)
      (fun x y => d x.1 y.1+e x.2 y.2) where
  coords := (splitAxes ι κ).trans (A.coords.prodCongr B.coords)
  volume_eq := (A.volume_eq.prod B.volume_eq).comp split_axes_volume
  pairing x y := by
    change d (A.coords (splitAxes ι κ x).1) (A.coords (splitAxes ι κ y).1) +
      e (B.coords (splitAxes ι κ x).2) (B.coords (splitAxes ι κ y).2) = _
    rw [A.pairing,B.pairing,split_axes_pair]

abbrev Indices6 := (Fin 3 ⊕ Fin 3)
abbrev Indices9 := (Fin 3 ⊕ Indices6)
abbrev Indices12 := (Indices6 ⊕ Indices6)

def chart6 : PhysicalChart Z Indices6 dot6 := pairChart singleChart singleChart
def chart9 : PhysicalChart Y Indices9 dot9 := pairChart singleChart chart6
def chart12 : PhysicalChart X Indices12 dot12 := pairChart chart6 chart6

lemma measure_pull_inverse {j : D ≃ᵐ E} (hj : MeasurePreserving j) (f : L D) :
    Lp.compMeasurePreserving j hj (Lp.compMeasurePreserving j.symm hj.symm f) = f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hj).trans ?_
  filter_upwards [hj.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hj.symm)]
    with x hx
  simp only [Function.comp_apply] at hx ⊢
  rwa [j.symm_apply_apply] at hx

def measurePull {j : D ≃ᵐ E} (hj : MeasurePreserving j) : L E ≃ₗᵢ[ℂ] L D :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ j hj)
    fun f => ⟨_,measure_pull_inverse hj f⟩

lemma measure_pull_ae {j : D ≃ᵐ E} (hj : MeasurePreserving j) (f : L E) :
    measurePull hj f =ᵐ[volume] (fun x => f (j x)) :=
  Lp.coeFn_compMeasurePreserving f hj

lemma measure_pull_symm {j : D ≃ᵐ E} (hj : MeasurePreserving j) (f : L D) :
    (measurePull hj).symm f = measurePull hj.symm f := by
  apply (measurePull hj).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (measure_pull_inverse hj f).symm

lemma measure_pull_integrable {j : D ≃ᵐ E} (hj : MeasurePreserving j) (f : L E) :
    Integrable (measurePull hj f) ↔ Integrable f :=
  (integrable_congr (measure_pull_ae hj f)).trans (hj.integrable_comp_emb j.measurableEmbedding)

end
end Stability

