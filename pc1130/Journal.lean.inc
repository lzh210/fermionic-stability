theorem form_eq_msT (Q : MSPoint) (ξ u : PC001130.Charge) (hu : Initial u)
    (he : ξ =ᵐ[volume] u) : chargeForm Q.m Q.μ ξ = msT Q u := by
  rw [form_eq, lab_T_congr_ae _ he, ms_T_scale Q hu]

/-- No default-zero convention for divergent Bochner integrals is needed. -/
theorem terms_integrable (Q : MSPoint) {ξ : PC001130.Charge} (hξ : InChargeDomain ξ) :
    Integrable (fun q => ‖ξ q‖^2 * msD Q q) ∧
    Integrable (exchangeDensity Q.m Q.μ ξ) := by
  obtain ⟨u,hu,he⟩ := (domain_iff ξ).mp hξ
  refine ⟨(ms_integrable Q hu).1.congr
    (he.symm.mono fun _ h => by simp only [h]), ?_⟩
  apply (reassociate_preserves.integrable_comp_emb reassociate.measurableEmbedding).mp
  apply ((lab_cross_integrable (msLab Q) hu).const_mul (msB Q)).congr
  have hs := site_ae he
  filter_upwards [hs, preserving_heavy.quasiMeasurePreserving.ae hs,
    preserving_light.quasiMeasurePreserving.ae hs, preserving_both.quasiMeasurePreserving.ae hs]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, exchange_eq, labCross, h₁, h₂, h₃, h₄]

/-- Rewriting the integral and passing to representatives here uses no
mass-window estimate. -/
theorem all_charges_iff_unitary (Q : MSPoint) :
    (∀ ξ : PC001130.Charge, InChargeDomain ξ → 0 ≤ chargeForm Q.m Q.μ ξ) ↔
      MSStable Q 0 := by
  have norm_eq : MSStable Q 0 ↔ Stable (msLab Q) 0 := by
    have zero : msCoupling Q 0 = 0 := zero_div _
    conv_rhs => rw [← zero]
    constructor
    · rintro ⟨C,hC⟩
      exact ⟨_, (ms_bound_iff Q 0 C).mp hC⟩
    · rintro ⟨C,hC⟩
      refine ⟨C/msB Q, (ms_bound_iff Q 0 _).mpr ?_⟩
      rwa [mul_div_cancel₀ C (ms_B_pos Q).ne']
  rw [norm_eq, unitary_stable_iff]
  have hb := ms_B_pos Q
  have hc : 0 < 2*π^2*msB Q := by positivity
  constructor
  · intro h u hu
    have hh := h u ((domain_iff u).mpr ⟨u,hu,Filter.EventuallyEq.rfl⟩)
    rw [form_eq] at hh
    exact nonneg_of_mul_nonneg_right hh hc
  · intro h ξ hξ
    obtain ⟨u,hu,he⟩ := (domain_iff ξ).mp hξ
    rw [form_eq, lab_T_congr_ae _ he]
    exact mul_nonneg hc.le (h u hu)

/-- The released position-space statement, for arbitrary Fourier maps
satisfying the source specification. -/
theorem all_charges_iff_journal (Q : MSPoint)
    {A B C T} (h : Journal.transforms A B C T) :
    (∀ ξ : PC001130.Charge, InChargeDomain ξ → 0 ≤ chargeForm Q.m Q.μ ξ) ↔
      Journal.bounded (Journal.MSForm A B C T Q.m Q.μ 0) := by
  obtain ⟨⟨_,fourier⟩,tensors⟩ := audited_source_model
  obtain ⟨_,_,hc,ht⟩ := JournalAudit.maps h
  have transport := (fourier.2.2.2.2 Q.m Q.μ 0 Q.mass Q.shift).1 T C ht hc .particles
  rw [JournalAudit.four_eq tensors h, JournalAudit.bounded_iff, transport.2.2.2.2.1,
    contact_stable_four Q 0 .particles, all_charges_iff_unitary]

/-- Apply the actual released journal theorem to the charge test on the supplied definitions. -/
theorem all_charges_iff_window (Q : MSPoint) :
    (∀ ξ : PC001130.Charge, InChargeDomain ξ → 0 ≤ chargeForm Q.m Q.μ ξ) ↔
      InSubsystemStabilityWindow Q.m := by
  obtain ⟨⟨A,B,C,T,h⟩, α, root, _, _, test⟩ := JournalAudit.verified.2
  have hα := (source_critical α).mp ((root α).mpr rfl)
  have bound := (test A B C T h Q.m Q.μ Q.μ Q.μ 0 0 0 Q.mass Q.shift Q.shift Q.shift).2.1
  rw [all_charges_iff_journal Q h, bound, window_iff Q.mass hα, max_le_iff, mem_Icc,
    and_comm, div_le_iff₀ Q.mass, div_le_iff₀ hα.1, mul_comm Q.m α]
