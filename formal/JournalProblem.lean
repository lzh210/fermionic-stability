import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
Independent transcription of the source problem. No project imports.

* MS = Moser and Seiringer, Math. Phys. Anal. Geom. 21, 19 (2018), pp. 3-4.
* CDFMT = Correggi et al., arXiv:1201.5740v1, pp. 5-7, with N = 2.

All waves and charges start in position space. The regular space in MS
(2.2) is read literally as nested Hilbert tensor products. The product
is defined by completing the span of position-space simple tensors in
the weighted Fourier norm. No choice of a self-adjoint extension is made.
-/

namespace Journal
open MeasureTheory Real Set
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev P := V × V
abbrev Q := V × P
abbrev X := P × P
abbrev Wave (D : Type) [MeasureSpace D] := Lp ℂ 2 (volume : Measure D)
abbrev Transform (D : Type) [MeasureSpace D] := Wave D ≃ₗᵢ[ℂ] Wave D
variable {D : Type} [MeasureSpace D]

def Fourier (n : ℕ) (dot : D → D → ℝ) (U : Transform D) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c^2 * (2*π)^n = 1 ∧
  ∀ f : Wave D, Integrable f → ∀ᵐ p,
    U f p = c * ∫ x, Complex.exp (-Complex.I * (dot x p : ℂ)) * f x

def transforms (A : Transform V) (B : Transform P) (C : Transform Q) (D₄ : Transform X) :=
  Fourier 3 (fun x p => ⟪x,p⟫) A ∧
  Fourier 6 (fun x p => ⟪x.1,p.1⟫ + ⟪x.2,p.2⟫) B ∧
  Fourier 9 (fun x p => ⟪x.1,p.1⟫ + (⟪x.2.1,p.2.1⟫ + ⟪x.2.2,p.2.2⟫)) C ∧
  Fourier 12 (fun x p => (⟪x.1.1,p.1.1⟫ + ⟪x.1.2,p.1.2⟫) +
    (⟪x.2.1,p.2.1⟫ + ⟪x.2.2,p.2.2⟫)) D₄

def Sob (U : Transform D) (w : D → ℝ) (f : Wave D) :=
  Integrable (fun p => w p * ‖U f p‖^2)

def tensor (S : Wave D → Prop) (T : Transform (D × D)) (w : D × D → ℝ)
    (h : Wave (D × D)) : Prop :=
  let graph := fun (f z : Wave (D × D)) => ∀ᵐ p, z p = (√(w p) : ℂ) * T f p
  ∃ z, graph h z ∧ z ∈ closure (Submodule.span ℂ
    {v | ∃ (f g : Wave D) (u : Wave (D × D)), S f ∧ S g ∧
      (∀ᵐ x, u x = f x.1 * g x.2) ∧ graph u v} : Set (Wave (D × D)))

def w₁ (p : V) := 1 + ‖p‖^2
def w₂ (p : P) := w₁ p.1 * w₁ p.2
def anti (f : Wave P) := ∀ᵐ x : P, f (x.2,x.1) = -f x

/-- Antisymmetric sector of H¹(R³) ⊗ H¹(R³) in the text following MS (2.3). -/
def pair (A : Transform V) (B : Transform P) (f : Wave P) :=
  anti f ∧ tensor (Sob A w₁) B w₂ f

/-- Regular part in MS (2.2). -/
def regular (A : Transform V) (B : Transform P) (D₄ : Transform X) :=
  tensor (pair A B) D₄ (fun p => w₂ p.1 * w₂ p.2)

def sector (ψ : Wave X) :=
  (∀ᵐ x : X, ψ ((x.1.2,x.1.1),x.2) = -ψ x) ∧
  (∀ᵐ x : X, ψ (x.1,(x.2.2,x.2.1)) = -ψ x)

/-- MS (2.1) and the denominator of (2.3). -/
def shifted (m μ : ℝ) (p : X) :=
  ‖p.1.1‖^2 + ‖p.1.2‖^2 + m⁻¹ * (‖p.2.1‖^2 + ‖p.2.2‖^2) + μ

/-- Labels false and true stand for 1 and 2. Complementing a label selects the spectator. -/
def atLabel (p : P) (i : Bool) := if i then p.2 else p.1

def trace (v : Wave Q) (p : X) (i j : Bool) :=
  v (atLabel p.1 i + atLabel p.2 j, atLabel p.1 (!i), atLabel p.2 (!j))

def potential (m μ : ℝ) (v : Wave Q) (p : X) :=
  ∑ i : Bool, ∑ j : Bool, (if i = j then (1:ℂ) else -1) *
    ((shifted m μ p : ℂ)⁻¹) * trace v p i j

def admissible (A : Transform V) (B : Transform P) (C : Transform Q) (D₄ : Transform X)
    (m μ : ℝ) (ψ φ : Wave X) (ξ : Wave Q) :=
  sector ψ ∧ regular A B D₄ φ ∧
    Sob C (fun q : Q => √(1 + ‖q.1‖^2 + ‖q.2.1‖^2 + ‖q.2.2‖^2)) ξ ∧
    ∀ᵐ p, D₄ ψ p = D₄ φ p + potential m μ (C ξ) p

/-- MS (2.5)-(2.9). The disjoint contribution enters with a minus sign in MSForm. -/
def kinetic (m μ : ℝ) (u : Wave X) (p : X) := shifted m μ p * ‖u p‖^2
def diagonal (m μ : ℝ) (v : Wave Q) (q : Q) :=
  ‖v q‖^2 * √(‖q.1‖^2/(1+m) + ‖q.2.1‖^2 + ‖q.2.2‖^2/m + μ)
def off (m μ : ℝ) (v : Wave Q) (i j : Bool) (p : X) :=
  conj (trace v p false false) * trace v p i j / (shifted m μ p : ℂ)

/-- MS (2.4). The real parameter γ is the α of that equation. -/
def MSForm (A : Transform V) (B : Transform P) (C : Transform Q) (D₄ : Transform X)
    (m μ γ : ℝ) (ψ : Wave X) (e : ℝ) : Prop :=
  ∃ φ ξ, admissible A B C D₄ m μ ψ φ ξ ∧
    let Φ₀ : ℝ := 2 * π^2 * (m/(m+1))^((3:ℝ)/2) * ∫ q, diagonal m μ (C ξ) q
    let Φ₁ := ∫ p, off m μ (C ξ) true false p
    let Φ₂ := ∫ p, off m μ (C ξ) false true p
    let Φ₃ := -(∫ p, off m μ (C ξ) true true p)
    ((∫ p, kinetic m μ (D₄ φ) p) - μ * ‖ψ‖^2 : ℝ) +
      4*((Φ₀ : ℂ) + Φ₁ + Φ₂ + Φ₃) + (4 * γ * ‖ξ‖^2 : ℝ) = (e : ℂ)

/-- CDFMT (2.5), in relative coordinates. -/
def symbol (m : ℝ) (p : P) := ‖p.1‖^2 + ‖p.2‖^2 + 2/(m+1) * ⟪p.1,p.2⟫

def G (m s : ℝ) (p : P) := ((symbol m p + s : ℝ) : ℂ)⁻¹
def L (m s : ℝ) (p : V) := 2 * π^2 * √(m*(m+2)/(m+1)^2 * ‖p‖^2 + s)

/-- CDFMT (2.7)-(2.12) at N = 2. -/
def relative (A : Transform V) (B : Transform P) (m s : ℝ) (ψ φ : Wave P) (ξ : Wave V) :=
  anti ψ ∧ anti φ ∧ Sob B (fun p : P => 1 + ‖p.1‖^2 + ‖p.2‖^2) φ ∧
    Sob A (fun p => √(w₁ p)) ξ ∧ ∀ᵐ p, B ψ p = B φ p + G m s p * (A ξ p.2 - A ξ p.1)

def diag3 (m s η : ℝ) (v : Wave V) (p : V) := (η + L m s p) * ‖v p‖^2
def off3 (m s : ℝ) (v : Wave V) (p : P) := conj (v p.1) * v p.2 * G m s p

/-- Relative form in CDFMT (2.11)-(2.15) for a particle of relative mass m. -/
def CDFMTForm (A : Transform V) (B : Transform P) (m s η : ℝ) (ψ : Wave P) (e : ℝ) :=
  ∃ φ ξ, relative A B m s ψ φ ξ ∧
    ((∫ p, symbol m p * ‖B φ p‖^2) + s * (‖φ‖^2 - ‖ψ‖^2) : ℝ) +
      2 * (((∫ p, diag3 m s η (A ξ) p : ℝ) : ℂ) + ∫ p, off3 m s (A ξ) p) = (e : ℂ)

/-- CDFMT (2.16) with N = 2. -/
def Λ (m : ℝ) := 2/π * (m+1)^2 * (1/√(m*(m+2)) - arcsin (1/(m+1)))

def bounded (F : Wave D → ℝ → Prop) :=
  ∃ b : ℝ, ∀ ψ e, ‖ψ‖ = 1 → F ψ e → b ≤ e

/-- All integrals exist for every admissible decomposition, at any finite coupling. -/
def Finite : Prop :=
  ∀ A B C D₄, transforms A B C D₄ → ∀ (m μ : ℝ), 0 < m → 0 < μ →
  (∀ ψ φ ξ, admissible A B C D₄ m μ ψ φ ξ →
    Integrable (kinetic m μ (D₄ φ)) ∧ Integrable (diagonal m μ (C ξ)) ∧
    ∀ i j, i = true ∨ j = true → Integrable (off m μ (C ξ) i j) ∧
      (∫ p, off m μ (C ξ) i j p).im = 0) ∧
  (∀ ψ φ ξ η, relative A B m μ ψ φ ξ →
    Integrable (fun p => symbol m p * ‖B φ p‖^2) ∧ Integrable (diag3 m μ η (A ξ)) ∧
      Integrable (off3 m μ (A ξ)) ∧ (∫ p, off3 m μ (A ξ) p).im = 0)

/-- Sharp stability in the original units, including the endpoints and collapse. -/
def Sharp : Prop :=
  (∃ A B C D₄, transforms A B C D₄) ∧
  ∃ α : ℝ, (∀ r : ℝ, (0 < r ∧ Λ (1/r) = 1) ↔ r = α) ∧
    136069656978993/10000000000000 < α ∧ α < 136069656978995/10000000000000 ∧
    ∀ A B C D₄, transforms A B C D₄ →
    ∀ (m μ s t γ η ζ : ℝ), 0 < m → 0 < μ → 0 < s → 0 < t →
    let F := MSForm A B C D₄ m μ γ
    (∃ ψ e, ‖ψ‖ = 1 ∧ F ψ e) ∧
    (bounded F ↔ max m (1/m) ≤ α) ∧
    (bounded F ↔ bounded (CDFMTForm A B m s η) ∧ bounded (CDFMTForm A B (1/m) t ζ)) ∧
    (max m (1/m) ≤ α → ∀ ψ e, F ψ e →
      -(625*(max 0 (-γ))^2)/(π^4*(m/(m+1))^3) * ‖ψ‖^2 ≤ e) ∧
    (α < max m (1/m) → ∀ b : ℝ, ∃ ψ e, ‖ψ‖ = 1 ∧ F ψ e ∧ e < b)

end
end Journal
