import Stability.ModelDomainFour

/-! Well-definedness and non-vacuity of the original source energies, including every complex off-diagonal integral. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {Q : MSPoint} {ψ : L Z} {e η : ℝ}

lemma audit_three_in_sector (Q : MSPoint) (h : form3 Q.m Q.μ η ψ e) : ψ ∈ trioSub := by
  obtain ⟨ξ,hd,_⟩ := h
  exact (mem_trio_iff _).mpr hd.1

lemma audit_three_nontrivial : ∃ ψ, ‖ψ‖=1 ∧ fermion3 ψ := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  have hp := h.1
  let Q : MSPoint := ⟨1/α/2,1,by positivity,one_pos⟩
  have ho : Q.m < 1/α := half_lt_self (by positivity)
  obtain ⟨ψ,e,hn,hf,_⟩ := contact_collapse_three h Q ho 0 0
  exact ⟨ψ,hn,(mem_trio_iff ψ).mp (audit_three_in_sector Q hf)⟩

theorem contact_cost_three (Q : MSPoint) (η : ℝ) (x : TrioSpace) (e : ℝ) :
    form3 Q.m Q.μ η x.val e ↔ x ∈ trioDomain (cdfPoint Q) ∧
      trioParticleCost (cdfPoint Q) (η/(2*π^2)) x = 1*e + controlShift (η/(2*π^2))*‖x‖^2 := by
  rw [contact_three_iff Q,one_mul]
  constructor
  · rintro ⟨f,u,hf,hx,rfl⟩
    have ha := ((cdf_domain _ _ _).mp hf).2
    refine ⟨⟨_,trio_admissible_wave hx ha⟩,?_⟩
    rw [trio_particle_eval (x:=x) _ hx ha,cdf_form_equality _ _ hf,trio_wave_norm,
      norm_congr_ae (show trioWaveOf x =ᵐ[volume] f from hx)]
    rfl
  rintro ⟨⟨u,hu⟩,he⟩
  have hd := (cdf_domain Q _ _).mpr ⟨trio_wave_fermionic x,hu⟩
  refine ⟨_,_,hd,EventuallyEq.rfl,?_⟩
  rw [trio_particle_value _ hu] at he
  rw [cdf_form_equality _ _ hd]
  exact add_right_cancel he

theorem contact_proper_three (Q : MSPoint) (η : ℝ) :
    properForm (form3 Q.m Q.μ η) fermion3 :=
  audit_proper trioSub (trioDomain (cdfPoint Q)) _ _ _ one_pos
    mem_trio_iff trio_sub_closed (fun _ _ => audit_three_in_sector Q) audit_three_nontrivial
    (trio_domain_dense _) (contact_cost_three Q η) (fun _ hx => trio_particle_scale _ hx)
    (fun _ hx _ hy => trio_particle_line _ hx hy)

theorem contact_validity_three (Q : MSPoint) (η : ℝ) : validity3 Q.m Q.μ η := by
  refine ⟨?_,?_,contact_proper_three Q η⟩
  · intro ψ ξ h
    have hd := (contact_inputs_three Q).mp h
    have hu := ((cdf_domain Q _ _).mp hd).2.charge
    obtain ⟨hk,hm,_⟩ := cdf_split_reg Q hd
    simp only [contact_regular_three Q,contact_exchange_three Q,contact_energy_three Q]
    exact ⟨hk,hm,(cdf_split_diag Q η hu).1,cdf_off_integrable Q hu,cdf_off_real Q ξ,
      Complex.ofReal_im _⟩
  intro ψ ξ ξ' h h'
  exact Lp.ext (trio_unique ((cdf_domain Q _ _).mp ((contact_inputs_three Q).mp h)).2
    ((cdf_domain Q _ _).mp ((contact_inputs_three Q).mp h')).2)

theorem contact_well_defined : Contact.WellDefined := by
  intro m μ s γ hm hμ hs
  let Q : MSPoint := ⟨m,μ,hm,hμ⟩
  let R : MSPoint := ⟨m,s,hm,hs⟩
  refine ⟨contact_validity_three Q γ,fun w => contact_validity_four Q w γ,
    contact_three_shift Q R rfl γ,contact_four_shift Q R rfl γ,?_⟩
  intro w v b
  exact (contact_lower_four Q w γ b).trans ((contact_lower_four Q .isotropic γ b).symm.trans
    ((by rw [contact_four_shift Q R rfl γ] :
      lower (form4 .isotropic Q.m Q.μ γ) b ↔ lower (form4 .isotropic R.m R.μ γ) b).trans
      ((contact_lower_four R .isotropic γ b).trans (contact_lower_four R v γ b).symm)))

theorem audited_threshold : Contact.WellDefined ∧ Contact.Threshold :=
  ⟨contact_well_defined,contact_threshold⟩

end
end Stability

