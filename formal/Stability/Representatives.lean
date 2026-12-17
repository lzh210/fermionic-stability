import Stability.SharpCharge

/-! Almost everywhere symmetry and the independence of all values from
the choice of measurable representatives in momentum space. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 600000

def AEFermionic (ψ : Wave) : Prop :=
  (∀ᵐ x, ψ (heavySwap x) = -ψ x) ∧ (∀ᵐ x, ψ (lightSwap x) = -ψ x)

def antisym (ψ : Wave) (x : Lab) :=
  (ψ x - ψ (heavySwap x) - ψ (lightSwap x) + ψ (bothSwap x))/4

lemma fermionic_ae {ψ : Wave} (hf : Fermionic ψ) : AEFermionic ψ :=
  ⟨Eventually.of_forall hf.1,Eventually.of_forall hf.2⟩

lemma antisym_fermionic (ψ : Wave) : Fermionic (antisym ψ) := by
  constructor <;> intro x <;> simp only [antisym,
    show heavySwap (heavySwap x) = x from rfl, show lightSwap (lightSwap x) = x from rfl,
    show heavySwap (lightSwap x) = bothSwap x from rfl,
    show lightSwap (heavySwap x) = bothSwap x from rfl,
    show bothSwap (heavySwap x) = lightSwap x from rfl,
    show bothSwap (lightSwap x) = heavySwap x from rfl] <;> ring

lemma antisym_measurable {ψ : Lab → ℂ} (h : Measurable ψ) : Measurable (antisym ψ) := by
  have := preserving_heavy.measurable
  have := preserving_light.measurable
  have := preserving_both.measurable
  unfold antisym
  fun_prop

lemma antisym_eq {ψ : Wave} (hf : AEFermionic ψ) : antisym ψ =ᵐ[volume] ψ := by
  filter_upwards [hf.1,hf.2,preserving_light.quasiMeasurePreserving.ae hf.1] with x hx hy hz
  change ψ (bothSwap x) = -ψ (lightSwap x) at hz
  rw [antisym,hx,hz,hy]
  ring

lemma fermionic_sub {ψ φ : Wave} (hψ : Fermionic ψ) (hφ : Fermionic φ) :
    Fermionic (ψ-φ) := by
  constructor <;> intro x <;> simp only [Pi.sub_apply,hψ.1,hφ.1,hψ.2,hφ.2,neg_sub_neg,
    neg_sub]

lemma fermionic_add {ψ φ : Wave} (hψ : Fermionic ψ) (hφ : Fermionic φ) :
    Fermionic (ψ+φ) := by
  constructor <;> intro x <;> simp only [Pi.add_apply,hψ.1,hφ.1,hψ.2,hφ.2,neg_add]

lemma fermionic_sub_ae {ψ φ : Wave} (hψ : AEFermionic ψ) (hφ : AEFermionic φ) :
    AEFermionic (ψ-φ) := by
  constructor
  · filter_upwards [hψ.1,hφ.1] with x hx hy
    simp only [Pi.sub_apply,hx,hy,neg_sub_neg,neg_sub]
  filter_upwards [hψ.2,hφ.2] with x hx hy
  simp only [Pi.sub_apply,hx,hy,neg_sub_neg,neg_sub]

lemma fermionic_add_ae {ψ φ : Wave} (hψ : AEFermionic ψ) (hφ : AEFermionic φ) :
    AEFermionic (ψ+φ) := by
  constructor
  · filter_upwards [hψ.1,hφ.1] with x hx hy
    simp only [Pi.add_apply,hx,hy,neg_add]
  filter_upwards [hψ.2,hφ.2] with x hx hy
  simp only [Pi.add_apply,hx,hy,neg_add]

lemma norm_congr_ae {X : Type*} [MeasureSpace X] {ψ φ : X → ℂ}
    (h : ψ =ᵐ[volume] φ) : massNorm ψ = massNorm φ :=
  integral_congr_ae (h.mono fun _ he => by simp only [he])

lemma site_ae {u v : Site → ℂ} (h : u =ᵐ[volume] v) :
    ∀ᵐ x : Lab, u (site x) = v (site x) := by
  have hi : ∀ᵐ z : Site × Momentum, u z.1 = v z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  exact (preserving_lab_map.symm _).quasiMeasurePreserving.ae hi

lemma singular_congr_ae (P : LabPoint) {u v : Site → ℂ} (h : u =ᵐ[volume] v) :
    singularWave P u =ᵐ[volume] singularWave P v := by
  have he := site_ae h
  filter_upwards [he,preserving_heavy.quasiMeasurePreserving.ae he,
    preserving_light.quasiMeasurePreserving.ae he,preserving_both.quasiMeasurePreserving.ae he]
    with x h₁ h₂ h₃ h₄
  simp only [singularWave,contacts,h₁,h₂,h₃,h₄]

lemma lab_T_congr_ae (P : LabPoint) {u v : Site → ℂ} (h : u =ᵐ[volume] v) :
    labT P u = labT P v := by
  have hd : labDiag P u =ᵐ[volume] labDiag P v :=
    h.mono fun _ he => by simp only [labDiag,he]
  have he := site_ae h
  have hx : labCross P u =ᵐ[volume] labCross P v := by
    filter_upwards [he,preserving_heavy.quasiMeasurePreserving.ae he,
      preserving_light.quasiMeasurePreserving.ae he,preserving_both.quasiMeasurePreserving.ae he]
      with x h₁ h₂ h₃ h₄
    simp only [labCross,h₁,h₂,h₃,h₄]
  rw [labT,labT,integral_congr_ae hd,integral_congr_ae hx]

lemma full_density_congr_ae (P : LabPoint) {ψ φ : Wave} {u v : Site → ℂ}
    (h : ψ =ᵐ[volume] φ) (k : u =ᵐ[volume] v) :
    fullDensity P ψ u =ᵐ[volume] fullDensity P φ v := by
  filter_upwards [h,singular_congr_ae P k] with x hx hy
  simp only [fullDensity,regularEnergy,regularPart,Pi.sub_apply,hx,hy]

lemma full_congr_ae (P : LabPoint) (ν : ℝ) {ψ φ : Wave} {u v : Site → ℂ}
    (h : ψ =ᵐ[volume] φ) (k : u =ᵐ[volume] v) :
    fullForm P ν ψ u = fullForm P ν φ v := by
  rw [fullForm,fullForm,integral_congr_ae (full_density_congr_ae P h k),norm_congr_ae h,
    norm_congr_ae k,lab_T_congr_ae P k]

theorem full_unique {P : LabPoint} (ν : ℝ) {ψ φ : Wave} {u v : Site → ℂ}
    (hu : Admissible P ψ u) (hv : Admissible P φ v) (h : ψ =ᵐ[volume] φ) :
    fullForm P ν ψ u = fullForm P ν φ v :=
  full_congr_ae P ν h (decomposition_unique hu hv h)

lemma admissible_congr {P : LabPoint} {ψ φ : Wave} {u v : Site → ℂ}
    (h : ψ =ᵐ[volume] φ) (k : u =ᵐ[volume] v) (hm : Measurable φ) (hn : Measurable v)
    (hu : Admissible P ψ u) : Admissible P φ v :=
  ⟨⟨hn,hu.charge.finite.congr (k.mono fun _ e => by simp only [e])⟩,hm,
    hu.finite.congr (h.mono fun _ e => by simp only [e]),hu.regular.congr (full_density_congr_ae P h k)⟩

theorem bound_at_ae {P : LabPoint} {ν C : ℝ} (h : BoundAt P ν C)
    {ψ : Wave} {u : Site → ℂ} (hf : AEFermionic ψ) (hu : Admissible P ψ u) :
    C*massNorm ψ ≤ fullForm P ν ψ u := by
  have he := antisym_eq hf
  have ha := admissible_congr he.symm EventuallyEq.rfl (antisym_measurable hu.measurable)
    hu.charge.measurable hu
  rw [← full_unique ν ha hu he,← norm_congr_ae he]
  exact h _ _ (antisym_fermionic ψ) ha

end
end Stability
