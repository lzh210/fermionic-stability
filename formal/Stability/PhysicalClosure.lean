import Stability.PhysicalAudit
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
The form closure and associated operator, stated directly in the same
particle L² spaces as PhysicalModel. We use unshifted real energies.
The Cauchy requirement always includes L² convergence or L² Cauchyness.
There is no presupposed charge space for the completed domain.
-/
open MeasureTheory Filter Set
open scoped Topology ComplexInnerProductSpace
namespace Contact
noncomputable section

variable {D : Type} [MeasureSpace D] (F : L D → ℝ → Prop)

def differences (u : ℕ → L D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
    ∃ d : ℝ, F (u n-u m) d ∧ |d| < ε

def closable : Prop :=
  ∀ (u : ℕ → L D) (a : ℕ → ℝ), (∀ n, F (u n) (a n)) →
    Tendsto u atTop (𝓝 0) → differences F u → Tendsto a atTop (𝓝 0)

def completed (x : L D) (e : ℝ) : Prop :=
  ∃ (u : ℕ → L D) (a : ℕ → ℝ), (∀ n, F (u n) (a n)) ∧
    Tendsto u atTop (𝓝 x) ∧ differences F u ∧ Tendsto a atTop (𝓝 e)

def formComplete : Prop :=
  ∀ (u : ℕ → L D) (a : ℕ → ℝ), (∀ n, F (u n) (a n)) →
    CauchySeq u → differences F u →
    ∃ x e, F x e ∧ Tendsto u atTop (𝓝 x) ∧ Tendsto a atTop (𝓝 e) ∧
      ∃ d : ℕ → ℝ, (∀ n, F (u n-x) (d n)) ∧ Tendsto d atTop (𝓝 0)

/-- The graph of the operator from the polarization of the completed form.
For complex vectors, testing all v also tests i times v. -/
def associated (x y : L D) : Prop :=
  ∃ c, completed F x c ∧ ∀ v e, completed F v e →
    completed F (x+v) (c + e + 2*(⟪y,v⟫).re)

def realizes (S : Submodule ℂ (L D)) [CompleteSpace S] (H : S →ₗ.[ℂ] S) : Prop :=
  IsSelfAdjoint H ∧ H.IsClosed ∧ Dense (H.domain : Set S) ∧
    (∀ x y : S, (x,y) ∈ H.graph ↔ associated F x.val y.val) ∧
    (∀ x : H.domain, completed F (x:S).val (⟪H x,(x:S)⟫).re) ∧
    (∀ b, lower F b ↔ ∀ x : H.domain, b*‖(x:S)‖^2 ≤ (⟪H x,(x:S)⟫).re)

def closureLaw (A : L D → Prop) : Prop :=
  closable F ∧ properForm (completed F) A ∧ formComplete (completed F) ∧
    (∀ x e, F x e → completed F x e) ∧ completed (completed F) = completed F ∧
    (∀ b, lower (completed F) b ↔ lower F b) ∧
    ∃ (S : Submodule ℂ (L D)) (_ : CompleteSpace S),
      (∀ x, x ∈ S ↔ A x) ∧ ∃! H : S →ₗ.[ℂ] S, realizes F S H

/-- Stability with the full form closure, including the endpoint. -/
def ClosureAtThreshold : Prop :=
  ∀ (m μ s γ : ℝ), 0 < m → 0 < μ → 0 < s →
    (stable (form3 m μ γ) → closureLaw (form3 m μ γ) fermion3) ∧
    ∀ w : Regularity, stable (form4 w m μ γ) →
      closureLaw (form4 w m μ γ) fermion4 ∧
      ∀ v, completed (form4 w m μ γ) = completed (form4 v m s γ)

end
end Contact
