import Stability.ModelFour

/-! An equivalence on the graph of the original energy, in both directions and for each regular Sobolev convention. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {Q : MSPoint} {ψ φ : L X} {ξ : L Y} {w : Regularity}
    {f g : Wave} {u v : LabCharge} {γ e : ℝ}

lemma fermion_four_ae (h : AEFermionic f) (he : g =ᵐ[volume] f) : AEFermionic g := by
  constructor
  · filter_upwards [he,preserving_heavy.quasiMeasurePreserving.ae he,h.1] with x hx hy hz
    rw [hx,hy,hz]
  filter_upwards [he,preserving_light.quasiMeasurePreserving.ae he,h.2] with x hx hy hz
  rw [hx,hy,hz]

lemma ms_potential_congr (Q : MSPoint) (h : u =ᵐ[volume] v) :
    msG Q u =ᵐ[volume] msG Q v := by
  rw [← ms_g_singular,← ms_g_singular]
  exact singular_congr_ae _ (h.mono fun x he => by simp only [amplitude,he])

lemma ms_wave_congr (Q : MSPoint) (h : f =ᵐ[volume] g) (k : u =ᵐ[volume] v) :
    msWave Q f u =ᵐ[volume] msWave Q g v := h.add (ms_potential_congr Q k)

lemma ms_data_congr (Q : MSPoint) (hf : MSDomain f u) (hg : MSDomain g v)
    (he : msWave Q f u =ᵐ[volume] msWave Q g v) : f =ᵐ[volume] g ∧ u =ᵐ[volume] v := by
  have hu := decomposition_unique (ms_admissible Q hf) (ms_admissible Q hg) he
  have hk : u =ᵐ[volume] v := by
    filter_upwards [hu] with q hq
    exact smul_right_injective ℂ (show (msB Q : ℂ) ≠ 0 by
      exact_mod_cast (ms_B_pos Q).ne') (by simpa only [amplitude,Complex.real_smul] using hq)
  refine ⟨?_,hk⟩
  filter_upwards [he,ms_potential_congr Q hk] with x hx hy
  simpa only [msWave,Pi.add_apply,hy,add_left_inj] using hx

lemma ms_data_to_classes (h : MSWeighted (Contact.weight w) f u) :
    ∃ (φ : L X) (ξ : L Y), inputs4 w φ ξ ∧ ⇑φ =ᵐ[volume] f ∧ ⇑ξ =ᵐ[volume] u := by
  have hd := weighted_to_ms (contact_weight w) _ _ h
  have hf := mass_mem hd.measurable (wave_L2 hd.measurable hd.regular)
  have hu := mass_mem hd.charge.measurable (initial_L2 hd.charge)
  have ha := hf.coeFn_toLp
  have hb := hu.coeFn_toLp
  refine ⟨_,_,⟨fermion_four_ae hd.fermionic ha,?_,?_⟩,ha,hb⟩
  · exact h.regular.congr (ha.symm.mono fun x hx => by simp only [hx])
  exact hd.charge.finite.congr (hb.symm.mono fun x hx => by simp only [initialWeight,hx])

theorem contact_four_iff (Q : MSPoint) :
    form4 w Q.m Q.μ γ ψ e ↔
    ∃ f u, MSWeighted (Contact.weight w) f u ∧
      ⇑ψ =ᵐ[volume] msWave Q f u ∧ msForm Q γ f u = e := by
  constructor
  · rintro ⟨φ,ξ,h,hs,hv⟩
    rw [contact_energy_four (Q:=Q) hs,Complex.ofReal_inj] at hv
    exact ⟨φ,ξ,contact_inputs_four.mp h,(contact_split_four Q).mp hs,hv⟩
  rintro ⟨f,u,h,hs,rfl⟩
  obtain ⟨φ,ξ,hd,hf,hu⟩ := ms_data_to_classes h
  have he := ms_wave_congr Q hf hu
  have hk : split4 Q.m Q.μ ψ φ ξ := (contact_split_four Q).mpr (hs.trans he.symm)
  refine ⟨φ,ξ,hd,hk,?_⟩
  rw [contact_energy_four (Q:=Q) hk,Complex.ofReal_inj]
  exact ms_unique Q γ (contact_domain_four hd) (weighted_to_ms (contact_weight w) _ _ h) he

lemma contact_make_four (Q : MSPoint) (γ : ℝ) (h : MSWeighted (Contact.weight w) f u) :
    ∃ ψ : L X, ‖ψ‖^2 = massNorm (msWave Q f u) ∧
      form4 w Q.m Q.μ γ ψ (msForm Q γ f u) := by
  have hd := ms_admissible Q (weighted_to_ms (contact_weight w) _ _ h)
  have hψ := mass_mem hd.measurable hd.finite
  exact ⟨hψ.toLp _,to_class_sq hψ,(contact_four_iff Q).mpr ⟨_,_,h,hψ.coeFn_toLp,rfl⟩⟩

theorem contact_lower_four (Q : MSPoint) (w : Regularity) (γ b : ℝ) :
    lower (form4 w Q.m Q.μ γ) b ↔ MSBound Q γ b := by
  rw [← ms_weighted_bound (contact_weight w)]
  constructor
  · intro h f u hd
    obtain ⟨ψ,he,hg⟩ := contact_make_four Q γ hd
    rw [← he]
    exact h _ _ hg
  intro h ψ e hg
  obtain ⟨f,u,hd,he,rfl⟩ := (contact_four_iff Q).mp hg
  rw [class_sq,norm_congr_ae he]
  exact h _ _ hd

end
end Stability

