import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
A standalone statement of the mass-threshold problem. All the variables in the
energies are momentum variables. There are no imports from the proposed proof.
The wave, its regular part and the charge are genuine complex L² classes.
A graph relates a normalized or unnormalized state to its real energy.
-/
open Real MeasureTheory Set
open scoped RealInnerProductSpace ComplexConjugate
namespace Contact
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev X := (V × V) × (V × V)
abbrev Y := V × V × V
abbrev Z := V × V
abbrev L (D : Type) [MeasureSpace D] := Lp ℂ 2 (volume : Measure D)

/-- The three Sobolev conventions for the regular part of (2.2). -/
inductive Regularity
  | isotropic
  | species
  | particles

def weight : Regularity → X → ℝ
  | .isotropic, ((p,q),(k,l)) => 1 + ‖p‖^2 + ‖q‖^2 + ‖k‖^2 + ‖l‖^2
  | .species, ((p,q),(k,l)) => (1 + ‖p‖^2 + ‖q‖^2) * (1 + ‖k‖^2 + ‖l‖^2)
  | .particles, ((p,q),(k,l)) => (1 + ‖p‖^2)*(1 + ‖q‖^2)*(1 + ‖k‖^2)*(1 + ‖l‖^2)

/- Moser and Seiringer (2018), equations (2.1) to (2.9).
   The masses in this convention are 1/2 and m/2. Their α is written γ. -/
def free4 (m : ℝ) (x : X) : ℝ :=
  ‖x.1.1‖^2 + ‖x.1.2‖^2 + (‖x.2.1‖^2 + ‖x.2.2‖^2)/m

def fermion4 (ψ : L X) : Prop :=
  (∀ᵐ x : X, ψ (x.1.swap,x.2) = -ψ x) ∧ (∀ᵐ x : X, ψ (x.1,x.2.swap) = -ψ x)

def inputs4 (w : Regularity) (φ : L X) (ξ : L Y) : Prop :=
  fermion4 φ ∧ Integrable (fun x => weight w x * ‖φ x‖^2) ∧
  Integrable (fun y : Y => √(1 + ‖y.1‖^2 + ‖y.2.1‖^2 + ‖y.2.2‖^2) * ‖ξ y‖^2)

def c11 (ξ : L Y) (x : X) := ξ (x.1.1 + x.2.1, x.1.2, x.2.2)
def c12 (ξ : L Y) (x : X) := ξ (x.1.1 + x.2.2, x.1.2, x.2.1)
def c21 (ξ : L Y) (x : X) := ξ (x.1.2 + x.2.1, x.1.1, x.2.2)
def c22 (ξ : L Y) (x : X) := ξ (x.1.2 + x.2.2, x.1.1, x.2.1)

def split4 (m μ : ℝ) (ψ φ : L X) (ξ : L Y) : Prop :=
  ∀ᵐ x, ψ x = φ x + (c11 ξ x - c12 ξ x - c21 ξ x + c22 ξ x) / (free4 m x + μ : ℝ)

def kinetic4 (m μ : ℝ) (φ : L X) (x : X) := (free4 m x + μ) * ‖φ x‖^2
def diagonal4 (m μ : ℝ) (ξ : L Y) (y : Y) :=
  ‖ξ y‖^2 * √(‖y.1‖^2/(1+m) + ‖y.2.1‖^2 + ‖y.2.2‖^2/m + μ)

def exchange4 (m μ : ℝ) (ξ : L Y) (c : L Y → X → ℂ) (x : X) :=
  conj (c11 ξ x) * c ξ x / (free4 m x + μ : ℝ)

def charge4 (m μ : ℝ) (ξ : L Y) : ℂ :=
  (2*π^2*(m/(m+1))^((3:ℝ)/2) * (∫ y, diagonal4 m μ ξ y) : ℝ) +
    (∫ x, exchange4 m μ ξ c21 x) + (∫ x, exchange4 m μ ξ c12 x) -
    (∫ x, exchange4 m μ ξ c22 x)

def energy4 (m μ γ : ℝ) (ψ φ : L X) (ξ : L Y) : ℂ :=
  ((∫ x, kinetic4 m μ φ x) - μ*‖ψ‖^2 : ℝ) + 4*charge4 m μ ξ + (4*γ*‖ξ‖^2 : ℝ)

def form4 (w : Regularity) (m μ γ : ℝ) (ψ : L X) (e : ℝ) : Prop :=
  ∃ (φ : L X) (ξ : L Y), inputs4 w φ ξ ∧ split4 m μ ψ φ ξ ∧ energy4 m μ γ ψ φ ξ = e

/- Correggi et al. (2012), equations (2.7) to (2.16) for N = 2.
   The relative-coordinate kinetic operator is used, with impurity mass m. -/
def free3 (m : ℝ) (z : Z) := ‖z.1‖^2 + ‖z.2‖^2 + 2/(m+1)*⟪z.1,z.2⟫
def regular3 (m s : ℝ) (ψ : L Z) (ξ : L V) (z : Z) :=
  ψ z - (ξ z.2 - ξ z.1) / (free3 m z + s : ℝ)
def fermion3 (ψ : L Z) : Prop := ∀ᵐ z : Z, ψ z.swap = -ψ z
def inputs3 (m s : ℝ) (ψ : L Z) (ξ : L V) : Prop :=
  fermion3 ψ ∧ Integrable (fun p : V => √(1 + ‖p‖^2) * ‖ξ p‖^2) ∧
  Integrable (fun z : Z => (1 + ‖z.1‖^2 + ‖z.2‖^2) * ‖regular3 m s ψ ξ z‖^2)
def diagonal3 (m s η : ℝ) (ξ : L V) (p : V) :=
  ‖ξ p‖^2 * (η + 2*π^2 * √(m*(m+2)/(m+1)^2 * ‖p‖^2 + s))
def exchange3 (m s : ℝ) (ξ : L V) (z : Z) :=
  conj (ξ z.1)*ξ z.2 / (free3 m z + s : ℝ)
def energy3 (m s η : ℝ) (ψ : L Z) (ξ : L V) : ℂ :=
  ((∫ z, free3 m z * ‖regular3 m s ψ ξ z‖^2) +
    s*(∫ z, ‖regular3 m s ψ ξ z‖^2) - s*‖ψ‖^2 : ℝ) +
    2*((∫ p, diagonal3 m s η ξ p) + (∫ z, exchange3 m s ξ z))
def form3 (m s η : ℝ) (ψ : L Z) (e : ℝ) : Prop :=
  ∃ ξ : L V, inputs3 m s ψ ξ ∧ energy3 m s η ψ ξ = e

def trimerScore (m : ℝ) :=
  2/π * (m+1)^2 * (1/√(m*(m+2)) - arcsin (1/(m+1)))

def critical (α : ℝ) : Prop := 0 < α ∧ trimerScore (1/α) = 1

variable {D : Type} [MeasureSpace D]

def stable (F : L D → ℝ → Prop) : Prop :=
  BddBelow {e : ℝ | ∃ ψ, ‖ψ‖ = 1 ∧ F ψ e}

def lower (F : L D → ℝ → Prop) (b : ℝ) : Prop := ∀ ψ e, F ψ e → b*‖ψ‖^2 ≤ e

def collapse (F : L D → ℝ → Prop) : Prop :=
  ∀ b : ℝ, ∃ ψ e, ‖ψ‖ = 1 ∧ F ψ e ∧ e < b

/-- The problem with arbitrary couplings and auxiliary shifts. -/
def Threshold : Prop :=
  ∃ α : ℝ, critical α ∧ (∀ β, critical β → β = α) ∧
    136069656978993/10000000000000 < α ∧ α < 136069656978995/10000000000000 ∧
    ∀ (m μ s t γ η₁ η₂ : ℝ), 0 < m → 0 < μ → 0 < s → 0 < t →
    ∀ w : Regularity,
      (stable (form4 w m μ γ) ↔ 1/α ≤ m ∧ m ≤ α) ∧
      (stable (form3 m s η₁) ↔ 1/α ≤ m) ∧
      (stable (form4 w m μ γ) ↔ stable (form3 m s η₁) ∧ stable (form3 (1/m) t η₂)) ∧
      (m ≤ 1 → (stable (form4 w m μ γ) ↔ stable (form3 m s η₁))) ∧
      (1/α ≤ m ∧ m ≤ α → lower (form4 w m μ γ)
        (-625*(max 0 (-γ))^2/(π^4*(m/(m+1))^3))) ∧
      (m < 1/α ∨ α < m → collapse (form4 w m μ γ)) ∧
      (m < 1/α → collapse (form3 m s η₁))

end
end Contact
