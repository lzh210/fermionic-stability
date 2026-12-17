import Stability.ModelProper

/-! The regular-weight source domain is a linear subspace, dense in exactly the antisymmetric sector for every positive mass. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {Q : MSPoint} {w : Regularity} {f g : Wave} {u v : LabCharge}
    {x y : FermionSpace} {ψ : L X} {e γ : ℝ}

lemma audit_four_in_sector (Q : MSPoint) (h : form4 w Q.m Q.μ γ ψ e) :
    ψ ∈ fermionSub := by
  obtain ⟨f,u,hf,he,_⟩ := (contact_four_iff Q).mp h
  exact (mem_fermion_iff ψ).mpr (fermion_four_ae
    (ms_fermionic Q (weighted_to_ms (contact_weight w) _ _ hf)) he)

lemma audit_four_nontrivial : ∃ ψ, ‖ψ‖=1 ∧ fermion4 ψ := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  let Q : MSPoint := ⟨α+1,1,by linarith [h.1],one_pos⟩
  have ho : Q.m ∉ Icc (1/α) α := fun e => (lt_add_one α).not_ge e.2
  obtain ⟨ψ,e,hn,hf,_⟩ := contact_collapse_four h Q ho 0 .isotropic 0
  exact ⟨ψ,hn,(mem_fermion_iff ψ).mp (audit_four_in_sector Q hf)⟩

lemma audit_weighted_add (hf : MSWeighted (Contact.weight w) f u)
    (hg : MSWeighted (Contact.weight w) g v) :
    MSWeighted (Contact.weight w) (f+g) (u+v) := by
  have hw := contact_weight w
  have hp (p : Lab) : 0 ≤ Contact.weight w p :=
    (show 0 ≤ waveWeight p by unfold waveWeight; positivity).trans (hw.lower p)
  exact ⟨fermionic_add_ae hf.fermionic hg.fermionic,hf.measurable.add hg.measurable,
    weighted_add hw.measurable hp hf.measurable hg.measurable hf.regular hg.regular,
    initial_add hf.charge hg.charge⟩

lemma audit_weighted_smul (hf : MSWeighted (Contact.weight w) f u) (z : ℂ) :
    MSWeighted (Contact.weight w) (z • f) (z • u) := by
  refine ⟨⟨?_,?_⟩,(measurable_const (a:=z)).smul hf.measurable,?_,initial_cmul z hf.charge⟩
  · filter_upwards [hf.fermionic.1] with p hp
    simp [hp]
  · filter_upwards [hf.fermionic.2] with p hp
    simp [hp]
  apply (hf.regular.const_mul (‖z‖^2)).congr
  filter_upwards with p
  rw [Pi.smul_apply,norm_smul,mul_pow,mul_left_comm]

lemma ms_distribute_add (Q : MSPoint) (f g : Wave) (u v : LabCharge) :
    msWave Q (f+g) (u+v) = msWave Q f u + msWave Q g v := by
  funext p
  simp only [msWave,msG,ms11,ms12,ms21,ms22,Pi.add_apply,smul_add,smul_sub]
  abel

lemma ms_distribute_smul (Q : MSPoint) (f : Wave) (u : LabCharge) (z : ℂ) :
    msWave Q (z • f) (z • u) = z • msWave Q f u := by
  funext p
  simp only [msWave,msG,ms11,ms12,ms21,ms22,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
    smul_eq_mul]
  ring

lemma ms_distribute_zero (Q : MSPoint) (f : Wave) : msWave Q f 0 = f := by
  funext p
  simp [msWave,msG,ms11,ms12,ms21,ms22]

def originalFourDomain (Q : MSPoint) (w : Regularity) : Submodule ℂ FermionSpace where
  carrier := MSClass Q (MSWeighted (Contact.weight w))
  zero_mem' := ⟨0,0,⟨(ms_pure_domain initial_zero).fermionic,measurable_zero,by simp,
    initial_zero⟩,by rw [ms_distribute_zero]; exact wave_zero⟩
  add_mem' := by
    rintro x y ⟨f,u,hf,hx⟩ ⟨g,v,hg,hy⟩
    exact ⟨_,_,audit_weighted_add hf hg,by
      rw [ms_distribute_add]
      exact (wave_add _ _).trans (hx.add hy)⟩
  smul_mem' := by
    rintro z x ⟨f,u,hf,hx⟩
    refine ⟨_,_,audit_weighted_smul hf z,?_⟩
    rw [ms_distribute_smul]
    exact (wave_smul z x).trans (hx.mono fun _ h => by simp only [Pi.smul_apply,h])

lemma original_four_le (Q : MSPoint) (w : Regularity) :
    originalFourDomain Q w ≤ fermionDomain (msLab Q) := by
  rintro x ⟨f,u,hf,hx⟩
  exact ⟨_,admissible_wave hx (ms_admissible Q (weighted_to_ms (contact_weight w) _ _ hf))⟩

lemma original_four_dense (Q : MSPoint) (w : Regularity) :
    Dense (originalFourDomain Q w : Set FermionSpace) := by
  intro x
  have ha := wave_cut_admissible (msLab Q) (wave_measurable x) (wave_integrable x)
  have ht (n : ℕ) : MSDomain (waveCut (waveOf x) n) 0 := by
    refine ⟨cut_fermionic (wave_fermionic x) n,(ha n).measurable,
      (wave_H1_iff (msLab Q) (ha n).measurable).mpr ?_,initial_zero⟩
    simpa only [fullDensity,regularPart,singular_zero,sub_zero] using (ha n).regular
  choose y hy using fun n => as_fermion (ht n).fermionic (ha n).measurable (ha n).finite
  refine mem_closure_iff_seq_limit.mpr ⟨y,fun n => ⟨_,_,
    ms_cut_weighted (contact_weight w) _ _ (ht n) (fourier_cut_wave _ _),?_⟩,
    fermion_limit_iff.mpr ?_⟩
  · rw [ms_distribute_zero]
    exact hy n
  apply (wave_cut_tendsto (wave_measurable x) (wave_integrable x)).congr
  intro n
  exact norm_congr_ae ((hy n).symm.sub EventuallyEq.rfl)


theorem contact_cost_four (Q : MSPoint) (w : Regularity) (γ : ℝ) (x : FermionSpace) (e : ℝ) :
    form4 w Q.m Q.μ γ x.val e ↔ x ∈ originalFourDomain Q w ∧
      particleCost (msLab Q) (msCoupling Q γ) x =
        msB Q*e + controlShift (msCoupling Q γ)*‖x‖^2 := by
  rw [contact_four_iff Q]
  constructor
  · rintro ⟨f,u,hf,hx,rfl⟩
    exact ⟨⟨f,u,hf,hx⟩,ms_particle_eval (x:=x) γ (weighted_to_ms (contact_weight w) _ _ hf) hx⟩
  rintro ⟨⟨f,u,hf,hx⟩,he⟩
  rw [ms_particle_eval γ (weighted_to_ms (contact_weight w) _ _ hf) hx] at he
  exact ⟨_,_,hf,hx,mul_left_cancel₀ (ms_B_pos Q).ne' (add_right_cancel he)⟩

theorem contact_proper_four (Q : MSPoint) (w : Regularity) (γ : ℝ) :
    properForm (form4 w Q.m Q.μ γ) fermion4 :=
  audit_proper fermionSub (originalFourDomain Q w) _ _ _ (ms_B_pos Q)
    mem_fermion_iff fermion_closed (fun _ _ => audit_four_in_sector Q) audit_four_nontrivial
    (original_four_dense Q w) (contact_cost_four Q w γ)
    (fun _ hx => particle_scale _ (original_four_le _ _ hx))
    (fun _ hx _ hy => particle_line _ (original_four_le _ _ hx) (original_four_le _ _ hy))

lemma four_isotropic_weight : MSWeighted (Contact.weight .isotropic) = MSDomain := by
  funext f u
  exact propext ⟨weighted_to_ms (contact_weight _) _ _,
    fun h => ⟨h.fermionic,h.measurable,h.regular,h.charge⟩⟩

theorem contact_four_shift (Q R : MSPoint) (h : R.m = Q.m) (γ : ℝ) :
    form4 .isotropic Q.m Q.μ γ = form4 .isotropic R.m R.μ γ := by
  funext ψ e
  apply propext
  rw [contact_four_iff Q,contact_four_iff R,four_isotropic_weight]
  constructor
  · rintro ⟨f,u,hd,he,rfl⟩
    obtain ⟨g,hg,hh,hv⟩ := ms_shift h γ hd
    exact ⟨g,u,hg,by rw [hh]; exact he,hv⟩
  rintro ⟨g,u,hd,he,rfl⟩
  obtain ⟨f,hf,hh,hv⟩ := ms_shift h.symm γ hd
  exact ⟨f,u,hf,by rw [hh]; exact he,hv⟩

theorem contact_validity_four (Q : MSPoint) (w : Regularity) (γ : ℝ) :
    validity4 w Q.m Q.μ γ := by
  refine ⟨?_,?_,contact_proper_four Q w γ⟩
  · intro φ ξ h
    have hd := contact_domain_four h
    obtain ⟨a,b,c,d⟩ := ms_integrable Q hd.charge
    obtain ⟨e₁,e₂,e₃⟩ := contact_exchanges Q ξ
    obtain ⟨r₁,r₂,r₃⟩ := ms_real Q ξ
    refine ⟨contact_kinetic_finite Q h,a,?_,?_,?_⟩
    · rintro j hj
      simp only [mem_insert_iff,mem_singleton_iff] at hj
      rcases hj with rfl|rfl|rfl
      · rw [e₁]
        exact ⟨b,r₁⟩
      · rw [e₂]
        exact ⟨c,r₂⟩
      rw [e₃]
      exact ⟨d,by simpa only [msPhi3,Complex.neg_im,neg_eq_zero] using r₃⟩
    · have ha := ms_admissible Q hd
      have hf := mass_mem ha.measurable ha.finite
      exact ⟨hf.toLp _,(contact_split_four Q).mpr hf.coeFn_toLp,fun ψ hψ =>
        Lp.ext (((contact_split_four Q).mp hψ).trans hf.coeFn_toLp.symm)⟩
    intro ψ he
    exact ⟨fermion_four_ae (ms_fermionic Q hd) ((contact_split_four Q).mp he),
      by rw [contact_energy_four (Q:=Q) he,Complex.ofReal_im]⟩
  intro ψ φ ξ φ' ξ' h k hx hy
  obtain ⟨ha,hb⟩ := ms_data_congr Q (contact_domain_four h) (contact_domain_four k)
    (((contact_split_four Q).mp hx).symm.trans ((contact_split_four Q).mp hy))
  exact ⟨Lp.ext ha,Lp.ext hb⟩


end
end Stability

