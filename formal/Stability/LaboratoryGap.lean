import Stability.LabExchange

/-! The diagonal part of the laboratory Jensen difference. The shift
at the intermediate mass may be larger than the interpolated shift. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 800000

structure LabMix (θ : ℝ) (P Q R : LabPoint) : Prop where
  weight : θ ∈ Icc (0:ℝ) 1
  mass : R.a = θ*P.a + (1-θ)*Q.a
  shift : θ*P.μ + (1-θ)*Q.μ ≤ R.μ

variable {P Q R : LabPoint} {θ : ℝ}

def labGap (θ : ℝ) (P Q R : LabPoint) (x : Lab) :=
  affineGap θ (1/labEnergy P x) (1/labEnergy Q x) (1/labEnergy R x)

def labDiagGap (θ : ℝ) (P Q R : LabPoint) (u : LabCharge) (x : Lab) :=
  labGap θ P Q R x * ‖u (site x)‖^2

lemma lab_mix_energy (h : LabMix θ P Q R) (x : Lab) :
    θ*labEnergy P x + (1-θ)*labEnergy Q x ≤ labEnergy R x := by
  unfold labEnergy
  rw [h.mass]
  linarith only [h.shift]

lemma lab_gap_nonneg (h : LabMix θ P Q R) (x : Lab) : 0 ≤ labGap θ P Q R x := by
  unfold labGap
  rw [← (laplace_gap (lab_energy_positive P x) (lab_energy_positive Q x)
    (lab_energy_positive R x) θ).2]
  exact integral_nonneg_of_ae (time_positive.mono fun t ht =>
    heat_jensen h.weight (lab_mix_energy h x) ht.le)

lemma lab_gap_slice (h : LabMix θ P Q R) (q : Site) :
    Integrable (fun p => labGap θ P Q R (labMap (q,p))) ∧
    (∫ p, labGap θ P Q R (labMap (q,p))) =
       2*π^2*(labD R q-(θ*labD P q+(1-θ)*labD Q q)) := by
  have he := fun p => lab_mix_energy h (labMap (q,p))
  simp only [contact_kinetic] at he
  simp only [labGap,contact_kinetic]
  exact shifted_resolvent_gap (lab_D_positive P q) (lab_D_positive Q q)
    (lab_D_positive R q) h.weight _ _ _ he

lemma diag_gap_slice (h : LabMix θ P Q R) (u : LabCharge) (q : Site) :
    Integrable (fun p => labDiagGap θ P Q R u (labMap (q,p))) ∧
    (∫ p, labDiagGap θ P Q R u (labMap (q,p))) =
      -(2*π^2)*affineGap θ (labDiag P u q) (labDiag Q u q) (labDiag R u q) := by
  obtain ⟨hi,hv⟩ := lab_gap_slice h q
  simp only [labDiagGap,lab_map_site]
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const,hv]
  unfold labDiag affineGap
  ring

theorem lab_diag_gap_identity (h : LabMix θ P Q R) {u : Site → ℂ} (hu : Initial u) :
    Integrable (labDiagGap θ P Q R u) ∧
    (∫ x, labDiagGap θ P Q R u x) = -(2*π^2)*affineGap θ
      (∫ q, labDiag P u q) (∫ q, labDiag Q u q) (∫ q, labDiag R u q) := by
  obtain ⟨hi,hv⟩ := affine_gap_integral (lab_diag_integrable P hu) (lab_diag_integrable Q hu)
    (lab_diag_integrable R hu) θ
  have hh : Integrable (fun x : Site × Momentum => labDiagGap θ P Q R u (labMap x))
      (volume.prod volume) := by
    apply prod_nonneg_integrable (f:=fun q p => labDiagGap θ P Q R u (labMap (q,p)))
    · have hm := hu.measurable
      have hm' : Measurable (labDiagGap θ P Q R u) := by
        unfold labDiagGap labGap affineGap labEnergy site
        fun_prop
      exact hm'.comp labMap.measurable
    · exact Eventually.of_forall fun q p => mul_nonneg (lab_gap_nonneg h _) (sq_nonneg _)
    · exact Eventually.of_forall fun q => (diag_gap_slice h u q).1
    simp_rw [fun q => (diag_gap_slice h u q).2]
    exact hi.const_mul _
  refine ⟨(preserving_lab_map.integrable_comp_emb labMap.measurableEmbedding).mp hh,?_⟩
  rw [← preserving_lab_map.integral_comp' (labDiagGap θ P Q R u),
    Measure.volume_eq_prod Site Momentum,integral_prod _ hh]
  simp_rw [fun q => (diag_gap_slice h u q).2]
  rw [integral_const_mul,hv]

end
end Stability
