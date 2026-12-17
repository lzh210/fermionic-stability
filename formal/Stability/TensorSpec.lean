import Stability.PositionSpec

/-!
Interpretations of the regular space in (2.2). Represent a Sobolev vector
by its weighted unitary Fourier transform in ordinary L². A tensor product
is characterized by the inner products on simple tensors and density of
their linear span in the complete space. All products below start from
position-space wave functions.
-/
open MeasureTheory Set
open scoped ComplexInnerProductSpace
namespace Contact
noncomputable section

variable {D : Type} [MeasureSpace D]

def bessel (U : L D ≃ₗᵢ[ℂ] L D) (w : D → ℝ) (f x : L D) : Prop :=
  ∀ᵐ p, x p = (√(w p) : ℂ) * U f p

def coordinates (U : L D ≃ₗᵢ[ℂ] L D) (w : D → ℝ) (A : L D → Prop) : Prop :=
  (∀ f, Integrable (fun p => w p * ‖U f p‖^2) ↔ ∃! x, bessel U w f x) ∧
  (∀ x, ∃! f, bessel U w f x) ∧
  (∀ f x, bessel U w f x → (A f ↔ A x) ∧
    ‖x‖^2 = ∫ p, w p * ‖U f p‖^2) ∧
  (∀ f g x y, bessel U w f x → bessel U w g y → ∀ c : ℂ,
    bessel U w (c • f + g) (c • x + y)) ∧
  ∃ S : Submodule ℂ (L D), IsClosed (S : Set (L D)) ∧ ∀ x, x ∈ S ↔ A x

def simpleTensor (f g : L D) (h : L (D × D)) : Prop :=
  ∀ᵐ z, h z = f z.1 * g z.2

def tensorSpace (U : L D ≃ₗᵢ[ℂ] L D) (T : L (D × D) ≃ₗᵢ[ℂ] L (D × D))
    (w : D → ℝ) (W : D × D → ℝ) (A : L D → Prop) (B : L (D × D) → Prop) : Prop :=
  coordinates U w A ∧ coordinates T W B ∧
  (∀ f g : L D, ∃! h, simpleTensor f g h) ∧
  (∀ f g h x y z, simpleTensor f g h → bessel U w f x → bessel U w g y →
    simpleTensor x y z → bessel T W h z) ∧
  (∀ f g f' g' : L D, ∀ h h', simpleTensor f g h → simpleTensor f' g' h' →
    ⟪h,h'⟫ = ⟪f,f'⟫*⟪g,g'⟫) ∧
  closure (Submodule.span ℂ {z | ∃ f g h x y, A f ∧ A g ∧ bessel U w f x ∧
    bessel U w g y ∧ simpleTensor f g h ∧ bessel T W h z} : Set (L (D × D))) =
      {z | B z}

def oneWeight (p : V) := 1+‖p‖^2
def twoWeight (z : Z) := 1+‖z.1‖^2+‖z.2‖^2
def bothWeight (z : Z) := oneWeight z.1 * oneWeight z.2

def TensorEquivalence : Prop :=
  ∀ C U T, unitaryFourier 3 (fun x p : V => inner ℝ x p) C →
    unitaryFourier 6 dot6 U → unitaryFourier 12 dot12 T →
    tensorSpace C U oneWeight bothWeight (fun _ => True) (fun _ => True) ∧
    tensorSpace U T twoWeight (weight .species) fermion3 fermion4 ∧
    tensorSpace U T bothWeight (weight .particles) fermion3 fermion4

end
end Contact

