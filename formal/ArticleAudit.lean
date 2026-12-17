import Stability.TensorAudit

/-!
Read the threshold in the form used in the abstract. This is a consumer
test for the public theorem. The proof below takes all its mathematical
inputs from that theorem. In particular no critical ratio, Fourier map,
analytic estimate, positivity of an energy, or domain property is assumed.
-/
open Contact Real Set
namespace ArticleAudit

/-- A direct test using the unit sphere in the physical wave space. -/
def bounded {D : Type} [MeasureTheory.MeasureSpace D] (F : L D → ℝ → Prop) : Prop :=
  ∃ B : ℝ, ∀ ψ e, ‖ψ‖ = 1 → F ψ e → B ≤ e

private theorem bounded_iff {D : Type} [MeasureTheory.MeasureSpace D] (F : L D → ℝ → Prop) :
    bounded F ↔ stable F := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro e ⟨ψ, hu, hf⟩
    exact hB ψ e hu hf
  · rintro ⟨B, hB⟩
    exact ⟨B, fun ψ e hu hf => hB (show e ∈ {e | ∃ ψ, ‖ψ‖ = 1 ∧ F ψ e} from ⟨ψ, hu, hf⟩)⟩

/-- A reader's restatement in position space. The first particle mass is 1/2
and the second is m/2. The two relative trimers are taken in their own units. -/
theorem article :
    ∃ α : ℝ, 136069656978993 / 10000000000000 < α ∧ α < 136069656978995 / 10000000000000 ∧
    (∀ x : ℝ, (0 < x ∧ trimerScore (1/x) = 1) ↔ x = α) ∧
    ∃ U₁ U₂ U₃ U₄, unitaryFourier 3 (fun x p : V => inner ℝ x p) U₁ ∧
    unitaryFourier 6 dot6 U₂ ∧ unitaryFourier 9 dot9 U₃ ∧ unitaryFourier 12 dot12 U₄ ∧
    ∀ (m μ s t γ η η' : ℝ), 0 < m → 0 < μ → 0 < s → 0 < t →
    ∀ w : Regularity,
    let F := position4 U₄ U₃ w m μ γ
    (∃ ψ e, ‖ψ‖ = 1 ∧ F ψ e) ∧
    (bounded F ↔ max m (1/m) ≤ α) ∧
    (bounded F ↔ bounded (position3 U₂ U₁ m s η) ∧
      bounded (position3 U₂ U₁ (1/m) t η')) ∧
    (max m (1/m) ≤ α → ∀ ψ e, F ψ e →
      -625 * (max 0 (-γ))^2 / (π^4 * (m/(m+1))^3) * ‖ψ‖^2 ≤ e) ∧
    (α < max m (1/m) → ∀ B : ℝ, ∃ ψ e, ‖ψ‖ = 1 ∧ F ψ e ∧ e < B) := by
  obtain ⟨⟨⟨⟨valid, threshold⟩, _⟩, fourier⟩, _⟩ := Stability.audited_source_model
  obtain ⟨α, hα, unique, hlo, hhi, compare⟩ := threshold
  obtain ⟨⟨U₄, h₄, _⟩, ⟨U₃, h₃, _⟩, ⟨U₂, h₂, _⟩, ⟨U₁, h₁, _⟩, maps⟩ := fourier
  refine ⟨α, hlo, hhi, fun x => ⟨unique x, fun h => h.symm ▸ hα⟩,
    U₁, U₂, U₃, U₄, h₁, h₂, h₃, h₄, ?_⟩
  intro m μ s t γ η η' hm hμ hs ht w
  have hi : 0 < 1/m := one_div_pos.mpr hm
  obtain ⟨_, graph, _, lo, stable4, drop⟩ := (maps m μ γ hm hμ).1 U₄ U₃ h₄ h₃ w
  have fst := ((maps m s η hm hs).2 U₂ U₁ h₂ h₁).2.2.2.2.1
  have snd := ((maps (1/m) t η' hi ht).2 U₂ U₁ h₂ h₁).2.2.2.2.1
  obtain ⟨test, _, both, _, bound, blowup, _⟩ := compare m μ s t γ η η' hm hμ hs ht w
  have interval : max m (1/m) ≤ α ↔ 1/α ≤ m ∧ m ≤ α := by
    rw [max_le_iff, and_comm, div_le_iff₀ hm, div_le_iff₀ hα.1, mul_comm m α]
  refine ⟨?_, (bounded_iff _).trans (stable4.trans (test.trans interval.symm)), ?_,
    fun h => (lo _).mpr (bound (interval.mp h)), ?_⟩
  · obtain ⟨ψ,e,hu,hf⟩ := ((valid m μ s γ hm hμ hs).2.1 w).2.2.2.1
    refine ⟨U₄.symm ψ,e,by simpa using hu,(graph _ _).mpr ?_⟩
    simpa using hf
  · exact (bounded_iff _).trans (stable4.trans (both.trans (and_congr
      ((bounded_iff _).trans fst).symm ((bounded_iff _).trans snd).symm)))
  · intro h
    apply drop.mpr
    apply blowup
    by_contra! bad
    exact (not_le.mpr h) (interval.mpr bad)

#print ArticleAudit.bounded
#check ArticleAudit.article
#print axioms ArticleAudit.article
end ArticleAudit
