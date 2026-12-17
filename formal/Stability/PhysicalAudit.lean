import Stability.PhysicalModel

/-!
Independent validity conditions for the two input graphs. There are no
hypotheses about convergence of the defining integrals. All are conclusions.
-/
open MeasureTheory Real Set
namespace Contact
noncomputable section

variable {D : Type} [MeasureSpace D]

def properForm (F : L D → ℝ → Prop) (A : L D → Prop) : Prop :=
  closure {ψ | ∃ e, F ψ e} = {ψ | A ψ} ∧
  (∃ ψ e, ‖ψ‖=1 ∧ F ψ e) ∧
  (∀ ψ e f, F ψ e → F ψ f → e=f) ∧
  (∀ ψ e, F ψ e → ∀ z : ℂ, F (z • ψ) (‖z‖^2*e)) ∧
  (∀ ψ φ e f, F ψ e → F φ f → ∃ b c, F (ψ+φ) b ∧ F (ψ-φ) c ∧ b+c=2*(e+f))

def validity4 (w : Regularity) (m μ γ : ℝ) : Prop :=
  (∀ φ ξ, inputs4 w φ ξ →
    Integrable (kinetic4 m μ φ) ∧ Integrable (diagonal4 m μ ξ) ∧
    (∀ c ∈ ({c21,c12,c22} : Set (L Y → X → ℂ)),
      Integrable (exchange4 m μ ξ c) ∧ (∫ x, exchange4 m μ ξ c x).im = 0) ∧
    (∃! ψ, split4 m μ ψ φ ξ) ∧
    (∀ ψ, split4 m μ ψ φ ξ → fermion4 ψ ∧ (energy4 m μ γ ψ φ ξ).im=0)) ∧
  (∀ ψ φ ξ φ' ξ', inputs4 w φ ξ → inputs4 w φ' ξ' →
    split4 m μ ψ φ ξ → split4 m μ ψ φ' ξ' → φ=φ' ∧ ξ=ξ') ∧
  properForm (form4 w m μ γ) fermion4

def validity3 (m s η : ℝ) : Prop :=
  (∀ ψ ξ, inputs3 m s ψ ξ →
    Integrable (fun z => free3 m z * ‖regular3 m s ψ ξ z‖^2) ∧
    Integrable (fun z => ‖regular3 m s ψ ξ z‖^2) ∧ Integrable (diagonal3 m s η ξ) ∧
    Integrable (exchange3 m s ξ) ∧ (∫ z, exchange3 m s ξ z).im=0 ∧
    (energy3 m s η ψ ξ).im=0) ∧
  (∀ ψ ξ ξ', inputs3 m s ψ ξ → inputs3 m s ψ ξ' → ξ=ξ') ∧
  properForm (form3 m s η) fermion3

def WellDefined : Prop :=
  ∀ m μ s γ : ℝ, 0 < m → 0 < μ → 0 < s →
    validity3 m μ γ ∧
    (∀ w, validity4 w m μ γ) ∧
    form3 m μ γ = form3 m s γ ∧
    form4 .isotropic m μ γ = form4 .isotropic m s γ ∧
    (∀ w v b, lower (form4 w m μ γ) b ↔ lower (form4 v m s γ) b)

end
end Contact
