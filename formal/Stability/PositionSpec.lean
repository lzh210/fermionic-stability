import Stability.PhysicalClosure

/-!
The Fourier representation of the source models. The four-body wave, regular
part and charge in position4 are in position space. In position3 the wave
and the charge are in relative position coordinates. We use the Bessel
potential definition of the Sobolev norms.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace
namespace Contact
noncomputable section

def dot6 (x p : Z) := ⟪x.1,p.1⟫+⟪x.2,p.2⟫
def dot9 (x p : Y) := ⟪x.1,p.1⟫+dot6 x.2 p.2
def dot12 (x p : X) := dot6 x.1 p.1+dot6 x.2 p.2

variable {D : Type} [MeasureSpace D]

/-- The angular-frequency convention with prefactor (2π)^(-n/2). -/
def unitaryFourier (n : ℕ) (dot : D → D → ℝ) (U : L D ≃ₗᵢ[ℂ] L D) : Prop :=
  ∀ f : L D, Integrable f → ∀ᵐ p, U f p = (√(((2*π)⁻¹)^n) : ℂ) *
    ∫ x, Complex.exp ((↑(-dot x p) : ℂ) * Complex.I) * f x

def position4 (U : L X ≃ₗᵢ[ℂ] L X) (C : L Y ≃ₗᵢ[ℂ] L Y)
    (w : Regularity) (m μ γ : ℝ) (ψ : L X) (e : ℝ) : Prop :=
  fermion4 ψ ∧ ∃ (φ : L X) (ξ : L Y),
    fermion4 φ ∧ Integrable (fun p => weight w p * ‖U φ p‖^2) ∧
    Integrable (fun p : Y => √(1+‖p.1‖^2+‖p.2.1‖^2+‖p.2.2‖^2) * ‖C ξ p‖^2) ∧
    split4 m μ (U ψ) (U φ) (C ξ) ∧
    ((∫ p, kinetic4 m μ (U φ) p) - μ*‖ψ‖^2 : ℝ) +
      4*charge4 m μ (C ξ) + (4*γ*‖ξ‖^2 : ℝ) = (e : ℂ)

def position3 (U : L Z ≃ₗᵢ[ℂ] L Z) (C : L V ≃ₗᵢ[ℂ] L V)
    (m s η : ℝ) (ψ : L Z) (e : ℝ) : Prop :=
  fermion3 ψ ∧ ∃ (φ : L Z) (ξ : L V), fermion3 φ ∧
    Integrable (fun p : V => √(1+‖p‖^2) * ‖C ξ p‖^2) ∧
    Integrable (fun p : Z => (1+‖p.1‖^2+‖p.2‖^2) * ‖U φ p‖^2) ∧
    U φ =ᵐ[volume] regular3 m s (U ψ) (C ξ) ∧
    ((∫ p, free3 m p * ‖U φ p‖^2) + s*‖φ‖^2 - s*‖ψ‖^2 : ℝ) +
      2*((∫ p, diagonal3 m s η (C ξ) p) + (∫ z, exchange3 m s (C ξ) z)) = (e : ℂ)

def equivalent (U : L D ≃ₗᵢ[ℂ] L D) (A : L D → Prop) (F G : L D → ℝ → Prop) : Prop :=
  (∀ ψ, A ψ ↔ A (U ψ)) ∧
  (∀ ψ e, F ψ e ↔ G (U ψ) e) ∧
  (∀ ψ e, completed F ψ e ↔ completed G (U ψ) e) ∧
  (∀ b, lower F b ↔ lower G b) ∧ (stable F ↔ stable G) ∧ (collapse F ↔ collapse G)

def FourierEquivalence : Prop :=
  (∃! U, unitaryFourier 12 dot12 U) ∧ (∃! C, unitaryFourier 9 dot9 C) ∧
  (∃! U, unitaryFourier 6 dot6 U) ∧ (∃! C, unitaryFourier 3 (fun x p : V => ⟪x,p⟫) C) ∧
  ∀ (m μ γ : ℝ), 0 < m → 0 < μ →
    (∀ U C, unitaryFourier 12 dot12 U → unitaryFourier 9 dot9 C →
      ∀ w, equivalent U fermion4 (position4 U C w m μ γ) (form4 w m μ γ)) ∧
    (∀ U C, unitaryFourier 6 dot6 U → unitaryFourier 3 (fun x p : V => ⟪x,p⟫) C →
      equivalent U fermion3 (position3 U C m μ γ) (form3 m μ γ))

end
end Contact
