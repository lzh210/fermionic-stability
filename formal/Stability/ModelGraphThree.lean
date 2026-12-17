import Stability.ModelFour
import Stability.CDFComparison
import Stability.TrioSpace

/-! The relative trimer on L² classes, with the two spectator arguments and the coefficient N−1 at N = 2. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {ψ : L Z} {ξ : L V} {Q : MSPoint} {η e : ℝ} {f : TrioWave} {u : Vector3}

lemma contact_regular_three (Q : MSPoint) (ψ : L Z) (ξ : L V) :
    regular3 Q.m Q.μ ψ ξ = cdfRegular Q ψ ξ := by
  unfold regular3
  simp only [contact_div]
  rfl

lemma contact_exchange_three (Q : MSPoint) (ξ : L V) :
    exchange3 Q.m Q.μ ξ = cdfEntry Q ξ := by
  unfold exchange3
  simp only [contact_div]
  rfl

lemma contact_inputs_three (Q : MSPoint) :
    inputs3 Q.m Q.μ ψ ξ ↔ CDFDomain Q ψ ξ := by
  rw [inputs3,contact_regular_three]
  constructor
  · rintro ⟨hf,hg,hh⟩
    exact ⟨hf,(Lp.stronglyMeasurable ψ).measurable,class_integrable ψ,
      (Lp.stronglyMeasurable ξ).measurable,hg,hh⟩
  intro h
  exact ⟨h.fermionic,h.weighted,h.regular⟩

lemma contact_energy_three (Q : MSPoint) (η : ℝ) (ψ : L Z) (ξ : L V) :
    energy3 Q.m Q.μ η ψ ξ = cdfForm Q η ψ ξ := by
  have hr : ↑(cdfOff Q ξ).re = cdfOff Q ξ :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (cdf_off_real Q ξ))
  rw [energy3,contact_regular_three Q,contact_exchange_three Q,class_sq ψ,cdfForm]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,hr]
  rfl

lemma cdf_to_classes (Q : MSPoint) (h : CDFDomain Q f u) (he : ⇑ψ =ᵐ[volume] f) :
    ∃ ξ : L V, CDFDomain Q ψ ξ ∧ ⇑ξ =ᵐ[volume] u := by
  have hu := mass_mem h.charge (trio_initial_iff.mp ⟨h.charge,h.weighted⟩).2
  have hf : TrioAEFermionic ψ := by
    filter_upwards [he,trio_preserving.quasiMeasurePreserving.ae he,h.fermionic] with p hx hy hz
    rw [hx,hy,hz]
  have hk := hu.coeFn_toLp
  have ha := ((cdf_domain Q f u).mp h).2
  refine ⟨hu.toLp _,(cdf_domain Q ψ _).mpr ⟨hf,?_,(Lp.stronglyMeasurable ψ).measurable,
    class_integrable ψ,ha.regular.congr (trio_density_congr (cdfPoint Q) he.symm hk.symm)⟩,hk⟩
  exact ⟨(Lp.stronglyMeasurable _).measurable,
    h.weighted.congr (hk.symm.mono fun x hx => by simp only [hx])⟩

theorem contact_three_iff (Q : MSPoint) :
    form3 Q.m Q.μ η ψ e ↔
    ∃ f u, CDFDomain Q f u ∧ ⇑ψ =ᵐ[volume] f ∧ cdfForm Q η f u = e := by
  constructor
  · rintro ⟨ξ,h,hv⟩
    rw [contact_energy_three Q,Complex.ofReal_inj] at hv
    exact ⟨ψ,ξ,(contact_inputs_three Q).mp h,EventuallyEq.rfl,hv⟩
  rintro ⟨f,u,h,he,rfl⟩
  obtain ⟨ξ,hd,_⟩ := cdf_to_classes Q h he
  refine ⟨ξ,(contact_inputs_three Q).mpr hd,?_⟩
  rw [contact_energy_three Q,Complex.ofReal_inj]
  exact cdf_unique Q η hd h he

lemma contact_make_three (Q : MSPoint) (η : ℝ) (h : CDFDomain Q f u) :
    ∃ ψ : L Z, ‖ψ‖^2 = massNorm f ∧ form3 Q.m Q.μ η ψ (cdfForm Q η f u) := by
  have hψ := mass_mem h.measurable h.finite
  exact ⟨hψ.toLp _,to_class_sq hψ,(contact_three_iff Q).mpr ⟨_,_,h,hψ.coeFn_toLp,rfl⟩⟩

theorem contact_lower_three (Q : MSPoint) (η b : ℝ) :
    lower (form3 Q.m Q.μ η) b ↔ CDFBound Q η b := by
  constructor
  · intro h f u hd
    obtain ⟨ψ,he,hg⟩ := contact_make_three Q η hd
    rw [← he]
    exact h _ _ hg
  intro h ψ e hg
  obtain ⟨f,u,hd,he,rfl⟩ := (contact_three_iff Q).mp hg
  rw [class_sq,norm_congr_ae he]
  exact h _ _ hd

theorem contact_three_shift (Q R : MSPoint) (h : R.m = Q.m) (η : ℝ) :
    form3 Q.m Q.μ η = form3 R.m R.μ η := by
  funext ψ e
  apply propext
  rw [contact_three_iff Q,contact_three_iff R]
  constructor
  · rintro ⟨f,u,hd,he,rfl⟩
    exact ⟨f,u,(cdf_shift h η hd).1,he,(cdf_shift h η hd).2⟩
  rintro ⟨f,u,hd,he,rfl⟩
  exact ⟨f,u,(cdf_shift h.symm η hd).1,he,(cdf_shift h.symm η hd).2⟩

end
end Stability

