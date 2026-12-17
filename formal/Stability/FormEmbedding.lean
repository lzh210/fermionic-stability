import Stability.FormCore
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Complete the form norm. Sequential closability is the exact input
that makes the extended inclusion into H injective. -/
open Real Set Filter UniformSpace
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (q : FormCore H)

abbrev FormSpace := Completion (EnergySpace q)
def formLift : EnergySpace q →ₗᵢ[ℂ] FormSpace q := Completion.toComplₗᵢ

lemma form_lift_dense : DenseRange (formLift q) := Completion.denseRange_coe

lemma form_lift_sq (x : EnergySpace q) : ‖formLift q x‖^2 = q.value (coreInclusion q x) := by
  rw [LinearIsometry.norm_map,energy_norm_sq]

lemma form_dist_sq (x y : EnergySpace q) :
    dist (formLift q x) (formLift q y)^2 = q.value (coreInclusion q x - coreInclusion q y) := by
  rw [dist_eq_norm,← map_sub,form_lift_sq,map_sub]

lemma form_cauchy_iff (u : ℕ → EnergySpace q) :
    CauchySeq (fun n => formLift q (u n)) ↔
      EnergyCauchy q.value (fun n => coreInclusion q (u n)) := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro hc ε hε
    obtain ⟨N,hN⟩ := hc (√ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [← form_dist_sq]
    exact (pow_lt_pow_left₀ (hN n hn m hm) dist_nonneg (by decide : 2 ≠ 0)).trans_eq
      (Real.sq_sqrt hε.le)
  intro hc ε hε
  obtain ⟨N,hN⟩ := hc (ε^2) (by positivity)
  refine ⟨N,fun n hn m hm => ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((form_dist_sq q _ _).trans_lt (hN n hn m hm))

lemma dense_sequence {E F : Type*} [TopologicalSpace F] [FrechetUrysohnSpace F]
    {f : E → F} (h : DenseRange f) (y : F) :
    ∃ u : ℕ → E, Tendsto (fun n => f (u n)) atTop (𝓝 y) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (h y)
  choose u hu using hv
  exact ⟨u,ht.congr fun n => (hu n).symm⟩

def formInclusion : EnergySpace q →L[ℂ] H :=
  (coreInclusion q).mkContinuous 1 fun x => by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [energy_norm_sq]
    exact q.lower (core_inclusion_mem q x)

variable [CompleteSpace H]

def formMap : FormSpace q →L[ℂ] H :=
  (formInclusion q).extend (formLift q).toContinuousLinearMap
    (form_lift_dense q) (formLift q).isometry.isUniformInducing

lemma form_map_lift (x : EnergySpace q) : formMap q (formLift q x) = coreInclusion q x :=
  (formInclusion q).extend_eq (formLift q).toContinuousLinearMap
    (form_lift_dense q) (formLift q).isometry.isUniformInducing x

omit [CompleteSpace H] in
lemma core_preimage {x : H} (hx : x ∈ q.domain) : ∃ u, coreInclusion q u = x :=
  ⟨(⟨x,hx⟩ : ↥q.domain),rfl⟩

theorem form_map_dense : DenseRange (formMap q) := by
  intro x
  apply closure_mono _ (q.dense x)
  intro y hy
  obtain ⟨u,rfl⟩ := core_preimage q hy
  exact ⟨_,form_map_lift q u⟩

lemma form_map_limit {v : FormSpace q} {u : ℕ → EnergySpace q}
    (ht : Tendsto (fun n => formLift q (u n)) atTop (𝓝 v)) :
    Tendsto (fun n => coreInclusion q (u n)) atTop (𝓝 (formMap q v)) ∧
      Tendsto (fun n => q.value (coreInclusion q (u n))) atTop (𝓝 (‖v‖^2)) := by
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def,form_map_lift] using
      ((formMap q).continuous.tendsto v).comp ht
  simpa only [form_lift_sq] using ht.norm.pow 2

theorem form_map_injective : Function.Injective (formMap q) := by
  suffices hh : ∀ v, formMap q v = 0 → v = 0 by
    intro v w hv
    exact sub_eq_zero.mp (hh (v-w) (by rw [map_sub,hv,sub_self]))
  intro v hv
  obtain ⟨u,ht⟩ := dense_sequence (form_lift_dense q) v
  obtain ⟨hl,hq⟩ := form_map_limit q ht
  rw [hv] at hl
  have hz := q.closable (fun n => coreInclusion q (u n)) (fun _ => core_inclusion_mem q _) hl
    ((form_cauchy_iff q u).mp ht.cauchySeq)
  simpa only [sq_eq_zero_iff,norm_eq_zero] using tendsto_nhds_unique hq hz

theorem form_map_lower {c : ℝ} (hc : ∀ x ∈ q.domain, c*‖x‖^2 ≤ q.value x)
    (v : FormSpace q) : c*‖formMap q v‖^2 ≤ ‖v‖^2 := by
  obtain ⟨u,ht⟩ := dense_sequence (form_lift_dense q) v
  obtain ⟨hl,hq⟩ := form_map_limit q ht
  exact le_of_tendsto_of_tendsto' ((hl.norm.pow 2).const_mul c) hq
    (fun _ => hc _ (core_inclusion_mem q _))

end
end Stability
