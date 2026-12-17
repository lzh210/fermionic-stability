import Stability.FourierForms

/-! The Fourier transforms of the position-space wave and charge yield exactly the two source graphs. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

lemma position_split_anti {m μ : ℝ} {ψ φ : L X} {ξ : L Y} (hf : fermion4 φ)
    (h : split4 m μ ψ φ ξ) : fermion4 ψ := by
  have ha : MeasurePreserving (fun x : X => (x.1.swap,x.2)) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
  have hb : MeasurePreserving (fun x : X => (x.1,x.2.swap)) :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  constructor
  · filter_upwards [h,hf.1,ha.quasiMeasurePreserving.ae h] with x hx ht hp
    rw [hp,ht,hx]
    simp only [free4,c11,c12,c21,c22,Prod.fst_swap,Prod.snd_swap,add_comm (‖x.1.2‖^2) (‖x.1.1‖^2)]
    ring
  filter_upwards [h,hf.2,hb.quasiMeasurePreserving.ae h] with x hx ht hp
  rw [hp,ht,hx]
  simp only [free4,c11,c12,c21,c22,Prod.fst_swap,Prod.snd_swap,add_comm (‖x.2.2‖^2) (‖x.2.1‖^2)]
  ring

theorem position_four_iff (m μ : ℝ) (γ : ℝ) (w : Regularity) (U : L X ≃ₗᵢ[ℂ] L X)
    (C : L Y ≃ₗᵢ[ℂ] L Y) (hu : unitaryFourier 12 dot12 U) (ψ : L X) (e : ℝ) :
    position4 U C w m μ γ ψ e ↔ form4 w m μ γ (U ψ) e := by
  constructor
  · rintro ⟨_,φ,ξ,hf,ha,hb,hs,he⟩
    refine ⟨U φ,C ξ,⟨(position_fermion4 hu φ).mp hf,ha,hb⟩,hs,?_⟩
    rw [energy4,U.norm_map,C.norm_map]
    exact he
  rintro ⟨g,u,hi,hs,he⟩
  refine ⟨(position_fermion4 hu ψ).mpr (position_split_anti hi.1 hs), U.symm g,C.symm u,
    (position_fermion4 hu _).mpr ?_,?_⟩
  · rw [U.apply_symm_apply]
    exact hi.1
  rw [U.apply_symm_apply,C.apply_symm_apply,C.symm.norm_map]
  rw [energy4,U.norm_map] at he
  exact ⟨hi.2.1,hi.2.2,hs,he⟩

variable {m s : ℝ} {ψ φ : L Z} {ξ : L V}

lemma position_three_weight (hφ : ⇑φ =ᵐ[volume] regular3 m s ψ ξ) :
    Integrable (fun p : Z => (1+‖p.1‖^2+‖p.2‖^2) * ‖φ p‖^2) ↔
      Integrable (fun p : Z => (1+‖p.1‖^2+‖p.2‖^2) * ‖regular3 m s ψ ξ p‖^2) := by
  apply integrable_congr
  filter_upwards [hφ] with p hp
  rw [hp]

lemma position_three_value (η : ℝ) (hφ : ⇑φ =ᵐ[volume] regular3 m s ψ ξ) :
    energy3 m s η ψ ξ = ((∫ p, free3 m p * ‖φ p‖^2) + s*‖φ‖^2 - s*‖ψ‖^2 : ℝ) +
      2*((∫ p, diagonal3 m s η ξ p) + (∫ z, exchange3 m s ξ z)) := by
  have h : (∫ p, free3 m p * ‖regular3 m s ψ ξ p‖^2) = ∫ p, free3 m p * ‖φ p‖^2 := by
    apply integral_congr_ae
    filter_upwards [hφ] with p hp
    rw [hp]
  have he : ‖φ‖^2 = ∫ p, ‖regular3 m s ψ ξ p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφ] with p hp
    rw [real_inner_self_eq_norm_sq,hp]
  rw [energy3,h,he]

lemma position_regular_exists (h : inputs3 m s ψ ξ) :
    ∃ φ : L Z, ⇑φ =ᵐ[volume] regular3 m s ψ ξ := by
  have hm : Measurable (regular3 m s ψ ξ) := by
    have hψ := (Lp.stronglyMeasurable ψ).measurable
    have hξ := (Lp.stronglyMeasurable ξ).measurable
    unfold regular3 free3
    fun_prop
  have hv : MemLp (regular3 m s ψ ξ) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    apply h.2.2.mono' (hm.norm.pow_const _).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _)
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))
  exact ⟨hv.toLp _,hv.coeFn_toLp⟩

lemma position_regular_anti (h : fermion3 ψ) (hφ : ⇑φ =ᵐ[volume] regular3 m s ψ ξ) :
    fermion3 φ := by
  filter_upwards [h,hφ,Measure.measurePreserving_swap.quasiMeasurePreserving.ae hφ] with p hp hf hg
  have he : free3 m p.swap = free3 m p := by
    simp only [free3,Prod.fst_swap,Prod.snd_swap]
    rw [real_inner_comm,add_comm (‖p.2‖^2)]
  change φ p.swap = regular3 m s ψ ξ p.swap at hg
  rw [hg,hf,regular3,regular3,he,hp]
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

theorem position_three_iff (m μ : ℝ) (η : ℝ) (U : L Z ≃ₗᵢ[ℂ] L Z)
    (C : L V ≃ₗᵢ[ℂ] L V) (hu : unitaryFourier 6 dot6 U) (ψ : L Z) (e : ℝ) :
    position3 U C m μ η ψ e ↔ form3 m μ η (U ψ) e := by
  constructor
  · rintro ⟨hf,φ,ξ,_,ha,hb,hs,he⟩
    refine ⟨C ξ,⟨(position_fermion3 hu ψ).mp hf,ha,(position_three_weight hs).mp hb⟩,?_⟩
    rw [position_three_value η hs,U.norm_map,U.norm_map]
    exact he
  rintro ⟨u,hi,he⟩
  obtain ⟨g,hg⟩ := position_regular_exists hi
  refine ⟨(position_fermion3 hu ψ).mpr hi.1, U.symm g,C.symm u,?_⟩
  rw [U.apply_symm_apply,C.apply_symm_apply,U.symm.norm_map]
  rw [position_three_value η hg,U.norm_map] at he
  have hanti : fermion3 (U.symm g) := by
    rw [position_fermion3 hu,U.apply_symm_apply]
    exact position_regular_anti hi.1 hg
  exact ⟨hanti,hi.2.1,(position_three_weight hg).mpr hi.2.2,hg,he⟩

end
end Stability

