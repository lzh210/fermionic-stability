import Stability.StripPair

/-! Two scalar integrals on a rectangle suffice. This file includes
the symmetry and the exact endpoint cancellation of the numerator. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

def directGram (c s u : ℝ) := gramCoef (jacV c) s (stripD c s u) (stripD c s u)
def crossGram (c s u : ℝ) := gramCoef (jacV c) s (stripD c s u) (stripD c s (-u))

def rectNumerator (L : LinearPrice) (c s u : ℝ) :=
  directGram c s u * diagonalTerm L c s u + directGram c s (-u) * diagonalTerm L c s (-u) +
    2*crossGram c s u * oppositeTerm L c s u

def rectWeight (c ρ s : ℝ) := (s^2+ρ^2*(1-s)^2)/(16*π*ρ*jacK c^2*jacU c^3)
def rectangleDensity (c : ℝ) (P : StripPlan) (x : Plane) :=
  rectWeight c P.ρ x.1 * rectNumerator (stripPrice c P x.1) c x.1 x.2 / (1-x.1)

lemma gram_coef_symm (v s x y : ℝ) : gramCoef v s x y = gramCoef v s y x := by
  rw [gramCoef,gramCoef,add_comm (x^2) (y^2),add_comm x y,mul_comm x y]

lemma opposite_even (L : LinearPrice) (c s u : ℝ) :
    oppositeTerm L c s (-u) = oppositeTerm L c s u := by
  simp only [oppositeTerm,neg_neg,neg_sq]
  exact scalar_pair_symm _ _ _ _ _ _ _ _ _ _ _ _

lemma numerator_even (L : LinearPrice) (c s u : ℝ) :
    rectNumerator L c s (-u) = rectNumerator L c s u := by
  simp only [rectNumerator,opposite_even,crossGram,neg_neg]
  rw [gram_coef_symm _ _ (stripD c s (-u)) (stripD c s u)]
  ring

theorem rectangle_even (c : ℝ) (P : StripPlan) (s u : ℝ) :
    rectangleDensity c P (s,-u) = rectangleDensity c P (s,u) := by
  simp only [rectangleDensity,numerator_even]

lemma opposite_limit (L : LinearPrice) (c u : ℝ) :
    oppositeTerm L c 1 u = -diagonalTerm L c 1 u := by
  simp [oppositeTerm,diagonalTerm,stripM,stripD,stripX,stripA,stripE,stripZ,stripB,
    scalarPair,scalarLinear]
  ring_nf

theorem numerator_limit (L : LinearPrice) (c u : ℝ) :
    rectNumerator L c 1 u = 0 := by
  simp [rectNumerator,opposite_limit,directGram,crossGram,diagonalTerm,stripM,
    stripD,stripX,stripA,stripE,stripZ,stripB]
  ring

lemma strip_factor_convert (c ρ s : ℝ) :
    stripFactor c ρ s * (2*π^2) = rectWeight c ρ s/(1-s) := by
  simp only [stripFactor,rectWeight,div_eq_mul_inv,mul_inv_rev]
  field_simp
  ring

theorem vector_density_eq {c s u : ℝ} {h z : Momentum} (P : StripPlan)
    (hc : 0 < c) (hc' : c < 1) (hs : s < 1) (g : StripData c s u h z) :
    vectorDensity c P s h z = rectangleDensity c P (s,u) := by
  have gm := strip_neg g
  simp only [vectorDensity,spatialSum,strip_diagonal _ hc hc' hs g,strip_diagonal _ hc hc' hs gm,
    strip_opposite _ hc hc' hs g,spatialGram,strip_d g,strip_d gm,rectangleDensity,rectNumerator,
    directGram,crossGram]
  rw [show ∀ x y z A B C : ℝ, x*(2*π^2*A)+2*y*(2*π^2*B)+z*(2*π^2*C)=
    (2*π^2)*(x*A+z*C+2*y*B) by intros; ring,← mul_assoc,strip_factor_convert]
  ring

end
end Stability
