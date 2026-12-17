import Stability.RegularCompletion

/-! The limiting charge need not have half a derivative. Boundedness
of the singular map and uniqueness on bare L² identify both limits when
the particle waves tend to zero. -/
open Real Set MeasureTheory Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 700000

variable {P : LabPoint} {ψ : ℕ → Lab → ℂ} {u : ℕ → Site → ℂ}

lemma regular_part_measurable {φ : Wave} {v : LabCharge} (h : Admissible P φ v) :
    Measurable (regularPart P φ v) :=
  h.measurable.sub (singular_measurable P h.charge.measurable)

lemma regular_part_sub (P : LabPoint) (φ τ : Wave) (v w : LabCharge) :
    regularPart P (φ-τ) (v-w) = regularPart P φ v - regularPart P τ w := by
  simp only [regularPart,singular_linear]
  abel

lemma singular_mass_limit (P : LabPoint) {v : Site → ℂ}
    (hu : ∀ n, Initial (u n)) (hv : Measurable v) (hi : Integrable (fun q => ‖v q‖^2))
    (ht : Tendsto (fun n => massNorm (u n-v)) atTop (𝓝 0)) :
    Tendsto (fun n => massNorm (singularWave P (u n)-singularWave P v)) atTop (𝓝 0) := by
  have hh := ht.const_mul (16*π^2/√P.μ)
  rw [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => mass_norm_nonneg _)
  intro n
  dsimp only
  rw [← singular_linear]
  exact (singular_bounded P ((hu n).measurable.sub hv)
    (L2_sub (hu n).measurable hv (initial_L2 (hu n)) hi)).2

lemma mass_limit_zero {X : Type*} [MeasureSpace X] {f : ℕ → X → ℂ} {g : X → ℂ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (fun x => ‖f n x‖^2))
    (hg : Measurable g) (hj : Integrable (fun x => ‖g x‖^2))
    (ht : Tendsto (fun n => massNorm (f n-g)) atTop (𝓝 0))
    (hl : Tendsto (fun n => massNorm (f n)) atTop (𝓝 0)) : g =ᵐ[volume] 0 := by
  have hh := (hl.add ht).const_mul 2
  rw [add_zero,mul_zero] at hh
  apply mass_norm_zero hj
  apply le_antisymm _ (mass_norm_nonneg _)
  apply ge_of_tendsto' hh
  intro n
  simpa only [sub_sub_cancel] using
    mass_sub_le (g:=f n-g) (hm n) ((hm n).sub hg) (hi n) (L2_sub (hm n) hg (hi n) hj)

lemma recombine_limit (ha : ∀ n, Admissible P (ψ n) (u n))
    {f : Lab → ℂ} {v : Site → ℂ} (hf : Measurable f) (hi : Integrable (regularEnergy P f))
    (hv : Measurable v) (hj : Integrable (fun q => ‖v q‖^2))
    (ht : Tendsto (fun n => massNorm (regularPart P (ψ n) (u n)-f)) atTop (𝓝 0))
    (hl : Tendsto (fun n => massNorm (u n-v)) atTop (𝓝 0)) :
    Tendsto (fun n => massNorm (ψ n-(f+singularWave P v))) atTop (𝓝 0) := by
  have hu := fun n => (ha n).charge
  have h₁ := fun n => regular_part_measurable (ha n)
  have h₂ := fun n => singular_measurable P (hu n).measurable
  have h₃ := singular_measurable P hv
  have hh := mass_add_zero
    (f:=fun n => regularPart P (ψ n) (u n)-f)
    (g:=fun n => singularWave P (u n)-singularWave P v)
    (fun n => (h₁ n).sub hf) (fun n => (h₂ n).sub h₃)
    (fun n => L2_sub (h₁ n) hf (regular_L2 P (h₁ n) (ha n).regular) (regular_L2 P hf hi))
    (fun n => L2_sub (h₂ n) h₃ (singular_admissible P (hu n)).finite
      (singular_bounded P hv hj).1)
    ht (singular_mass_limit P hu hv hj hl)
  apply hh.congr
  intro n
  congr 1
  funext x
  simp only [regularPart,Pi.add_apply,Pi.sub_apply]
  abel

theorem vanishing_components (ha : ∀ n, Admissible P (ψ n) (u n))
    (hl : Tendsto (fun n => massNorm (ψ n)) atTop (𝓝 0))
    (hc : EnergyCauchy massNorm u)
    (hr : EnergyCauchy (regularCost P) (fun n => regularPart P (ψ n) (u n))) :
    Tendsto (fun n => massNorm (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => regularCost P (regularPart P (ψ n) (u n))) atTop (𝓝 0) := by
  obtain ⟨v,hv,hj,h₁⟩ := mass_complete (fun n => (ha n).charge.measurable)
    (fun n => initial_L2 (ha n).charge) hc
  obtain ⟨f,hf,hi,h₂,h₃⟩ := regular_complete P (fun n => regular_part_measurable (ha n))
    (fun n => (ha n).regular) hr
  have hsm := singular_measurable P hv
  have hs := (singular_bounded P hv hj).1
  have hz := mass_limit_zero (fun n => (ha n).measurable) (fun n => (ha n).finite)
    (hf.add hsm) (L2_add hf hsm (regular_L2 P hf hi) hs)
    (recombine_limit ha hf hi hv hj h₃ h₁) hl
  have h0 : v =ᵐ[volume] 0 := by
    apply singular_unique (P:=P) hj
    apply hi.congr
    filter_upwards [hz] with x hx
    change f x + singularWave P v x = 0 at hx
    simp only [regularEnergy,show f x = -singularWave P v x from eq_neg_of_add_eq_zero_left hx,
      norm_neg]
  have h4 : f =ᵐ[volume] 0 := by
    filter_upwards [hz,singular_congr_ae P h0] with x hx hy
    change f x + singularWave P v x = 0 at hx
    rw [hy] at hx
    simpa [singularWave,contacts] using hx
  constructor
  · apply h₁.congr
    intro n
    apply norm_congr_ae
    filter_upwards [h0] with q hq
    simp [hq]
  apply h₂.congr
  intro n
  apply integral_congr_ae
  filter_upwards [h4] with x hx
  simp [regularEnergy,hx]

end
end Stability
