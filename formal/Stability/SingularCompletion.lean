import Stability.WeightedCompletion
import Stability.Vanishing

/-! An abstract injectivity criterion for completions of forms in
regular and singular coordinates. A limit in the bare charge L² space
suffices for uniqueness. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 760000

variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]

structure SingularMap (G : (X → ℂ) → Y → ℂ) (E : Y → ℝ) (M : ℝ) : Prop where
  measurable : ∀ {v}, Measurable v → Measurable (G v)
  sub : ∀ u v, G (u-v) = G u - G v
  bounded : ∀ {v}, Measurable v → Integrable (fun x => ‖v x‖^2) →
    Integrable (fun y => ‖G v y‖^2) ∧ massNorm (G v) ≤ M*massNorm v
  unique : ∀ {v}, Integrable (fun x => ‖v x‖^2) →
    Integrable (fun y => E y * ‖G v y‖^2) → v =ᵐ[volume] 0

variable {G : (X → ℂ) → Y → ℂ} {E : Y → ℝ} {M C : ℝ}
  {ψ : ℕ → Y → ℂ} {u : ℕ → X → ℂ}

lemma singular_map_continuous (h : SingularMap G E M)
    (hu : ∀ n, Measurable (u n)) (hi : ∀ n, Integrable (fun x => ‖u n x‖^2))
    {v : X → ℂ} (hv : Measurable v) (hj : Integrable (fun x => ‖v x‖^2))
    (ht : Tendsto (fun n => massNorm (u n-v)) atTop (𝓝 0)) :
    Tendsto (fun n => massNorm (G (u n)-G v)) atTop (𝓝 0) := by
  have hh := ht.const_mul M
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => mass_norm_nonneg _)
  intro n
  dsimp only
  rw [← h.sub]
  exact (h.bounded ((hu n).sub hv) (L2_sub (hu n) hv (hi n) hj)).2

lemma singular_map_null (h : SingularMap G E M) {v : X → ℂ}
    (hv : Measurable v) (hj : Integrable (fun x => ‖v x‖^2))
    (hz : v =ᵐ[volume] 0) : G v =ᵐ[volume] 0 := by
  obtain ⟨hi,he⟩ := h.bounded hv hj
  have h0 : massNorm v = 0 := by simpa [massNorm] using norm_congr_ae hz
  rw [h0,mul_zero] at he
  exact mass_norm_zero hi (he.antisymm (mass_norm_nonneg _))

theorem singular_completion_injective (h : SingularMap G E M) (hC : 0 < C)
    (he : ∀ y, C ≤ E y) (hm : Measurable E)
    (hψ : ∀ n, Measurable (ψ n)) (hp : ∀ n, Integrable (fun y => ‖ψ n y‖^2))
    (hu : ∀ n, Measurable (u n)) (hi : ∀ n, Integrable (fun x => ‖u n x‖^2))
    (hj : ∀ n, Integrable (fun y => E y * ‖(ψ n-G (u n)) y‖^2))
    (hl : Tendsto (fun n => massNorm (ψ n)) atTop (𝓝 0))
    (hc : EnergyCauchy massNorm u)
    (hr : EnergyCauchy (weightedCost E) (fun n => ψ n-G (u n))) :
    Tendsto (fun n => massNorm (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => weightedCost E (ψ n-G (u n))) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv',h₁⟩ := mass_complete hu hi hc
  let f := fun n => ψ n-G (u n)
  have hfm : ∀ n, Measurable (f n) := fun n => (hψ n).sub (h.measurable (hu n))
  obtain ⟨g,hg,hg',h₂,h₃⟩ := weighted_cost_complete hC he hm hfm hj hr
  have hgi := (weighted_cost_L2 hC he hg hg').1
  have hsm := h.measurable hv
  have hsi := (h.bounded hv hv').1
  have hl' : Tendsto (fun n => massNorm (ψ n-(g+G v))) atTop (𝓝 0) := by
    have hs := singular_map_continuous h hu hi hv hv' h₁
    have hh := mass_add_zero
      (f:=fun n => f n - g) (g:=fun n => G (u n)-G v)
      (fun n => (hfm n).sub hg) (fun n => (h.measurable (hu n)).sub hsm)
      (fun n => L2_sub (hfm n) hg (weighted_cost_L2 hC he (hfm n) (hj n)).1 hgi)
      (fun n => L2_sub (h.measurable (hu n)) hsm (h.bounded (hu n) (hi n)).1 hsi) h₃ hs
    apply hh.congr
    intro n
    congr 1
    dsimp only [f]
    abel
  have hz := mass_limit_zero hψ hp (hg.add hsm) (L2_add hg hsm hgi hsi) hl' hl
  have h0 : v =ᵐ[volume] 0 := by
    apply h.unique hv'
    apply hg'.congr
    filter_upwards [hz] with y hy
    change g y + G v y = 0 at hy
    rw [eq_neg_of_add_eq_zero_left hy,norm_neg]
  have h4 : g =ᵐ[volume] 0 := by
    filter_upwards [hz,singular_map_null h hv hv' h0] with y hy hs
    change g y + G v y = 0 at hy
    simpa [hs] using hy
  constructor
  · apply h₁.congr
    intro n
    apply norm_congr_ae
    filter_upwards [h0] with x hx
    simp [hx]
  apply h₂.congr
  intro n
  apply integral_congr_ae
  filter_upwards [h4] with y hy
  simp [hy,f]

theorem lab_singular_map (P : LabPoint) :
    SingularMap (singularWave P) (labEnergy P) (16*π^2/√P.μ) :=
  ⟨singular_measurable P,singular_linear P,singular_bounded P,singular_unique⟩

end
end Stability

