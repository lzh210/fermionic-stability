import Stability.FourierTransport

/-! Transfer unit-sphere energies and graph completions by the same surjective isometry. -/
open MeasureTheory Filter Real Set Contact
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 740000

variable {D E : Type} [MeasureSpace D] [MeasureSpace E]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {d : D → D → ℝ} {e : E → E → ℝ}


variable {F G : L D → ℝ → Prop}

lemma position_completed (U : L D ≃ₗᵢ[ℂ] L D) (h : ∀ x e, F x e ↔ G (U x) e)
    {x : L D} {e : ℝ} (hx : completed F x e) : completed G (U x) e := by
  obtain ⟨u,a,ha,ht,hd,he⟩ := hx
  refine ⟨U ∘ u,a,fun n => (h _ _).mp (ha n),(U.continuous.tendsto x).comp ht,?_,he⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hd ε hε
  refine ⟨N,?_⟩
  intro n hn m hm
  obtain ⟨d,hf,hle⟩ := hN n hn m hm
  exact ⟨d,by simpa only [Function.comp_apply,map_sub] using (h _ _).mp hf,hle⟩

lemma position_equivalent (U : L D ≃ₗᵢ[ℂ] L D) {A : L D → Prop}
    (ha : ∀ x, A x ↔ A (U x)) (h : ∀ x e, F x e ↔ G (U x) e) : equivalent U A F G := by
  have hi (x : L D) (e : ℝ) : G x e ↔ F (U.symm x) e := by
    rw [h,U.apply_symm_apply]
  have he (e : ℝ) : (∃ x, ‖x‖=1 ∧ F x e) ↔ ∃ x, ‖x‖=1 ∧ G x e := by
    constructor
    · rintro ⟨x,hx,hf⟩
      exact ⟨U x,(U.norm_map x).trans hx,(h x e).mp hf⟩
    rintro ⟨x,hx,hg⟩
    exact ⟨U.symm x,(U.symm.norm_map x).trans hx,(hi x e).mp hg⟩
  refine ⟨ha,h,?_,?_,?_,?_⟩
  · intro x e
    refine ⟨position_completed U h,fun hx => ?_⟩
    simpa only [U.symm_apply_apply] using position_completed U.symm hi hx
  · intro b
    constructor
    · intro hl x e hg
      simpa only [U.symm.norm_map] using hl _ e ((hi x e).mp hg)
    intro hl x e hf
    simpa only [U.norm_map] using hl _ e ((h x e).mp hf)
  · unfold stable
    rw [show {e | ∃ x, ‖x‖=1 ∧ F x e} = {e | ∃ x, ‖x‖=1 ∧ G x e} from Set.ext he]
  constructor
  · intro hc b
    obtain ⟨x,e,hx,hf,hb⟩ := hc b
    obtain ⟨y,hy,hg⟩ := (he e).mp ⟨x,hx,hf⟩
    exact ⟨y,e,hy,hg,hb⟩
  intro hc b
  obtain ⟨x,e,hx,hg,hb⟩ := hc b
  obtain ⟨y,hy,hf⟩ := (he e).mpr ⟨x,hx,hg⟩
  exact ⟨y,e,hy,hf,hb⟩

lemma position_fermion3 {U : L Z ≃ₗᵢ[ℂ] L Z} (hu : unitaryFourier 6 dot6 U) (ψ : L Z) :
    fermion3 ψ ↔ fermion3 (U ψ) := by
  let σ : Z ≃ᵐ Z := MeasurableEquiv.prodComm
  apply chart_anti chart6 hu (σ:=σ) Measure.measurePreserving_swap _ ψ
  intro x y
  exact add_comm _ _

lemma position_fermion4 {U : L X ≃ₗᵢ[ℂ] L X} (hu : unitaryFourier 12 dot12 U) (ψ : L X) :
    fermion4 ψ ↔ fermion4 (U ψ) := by
  let σ : Z ≃ᵐ Z := MeasurableEquiv.prodComm
  let ι := MeasurableEquiv.refl Z
  apply and_congr
  · apply chart_anti chart12 hu (σ:=σ.prodCongr ι)
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)) _ ψ
    intro x y
    exact congrArg (· + dot6 x.2 y.2) (add_comm _ _)
  apply chart_anti chart12 hu (σ:=ι.prodCongr σ)
    ((MeasurePreserving.id _).prod Measure.measurePreserving_swap) _ ψ
  intro x y
  exact congrArg (dot6 x.1 y.1 + ·) (add_comm _ _)

end
end Stability

