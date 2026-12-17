import Stability.FormEmbedding

/-! The graph of the closed quadratic form, expressed by limits of
initial vectors. Its domain is the range of an injective bounded map
from a Hilbert space, with value given by the squared Hilbert norm. -/
open Real Set Filter UniformSpace
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (q : FormCore H)

def FormLimit (x : H) (c : ℝ) : Prop :=
  ∃ u : ℕ → H, (∀ n, u n ∈ q.domain) ∧ Tendsto u atTop (𝓝 x) ∧
    EnergyCauchy q.value u ∧ Tendsto (fun n => q.value (u n)) atTop (𝓝 c)

variable [CompleteSpace H]

theorem form_limit_iff (x : H) (c : ℝ) :
    FormLimit q x c ↔ ∃ v : FormSpace q, formMap q v = x ∧ ‖v‖^2 = c := by
  constructor
  · rintro ⟨u,hu,ht,hc,hl⟩
    choose w hw using fun n => core_preimage q (hu n)
    have he : (fun n => coreInclusion q (w n)) = u := funext hw
    have hh := (form_cauchy_iff q w).mpr (by rw [he]; exact hc)
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hh
    obtain ⟨hf,hg⟩ := form_map_limit q hv
    rw [he] at hf
    simp only [hw] at hg
    exact ⟨v,tendsto_nhds_unique hf ht,tendsto_nhds_unique hg hl⟩
  rintro ⟨v,rfl,rfl⟩
  obtain ⟨u,ht⟩ := dense_sequence (form_lift_dense q) v
  obtain ⟨hf,hg⟩ := form_map_limit q ht
  exact ⟨fun n => coreInclusion q (u n),fun _ => core_inclusion_mem q _,hf,
    (form_cauchy_iff q u).mp ht.cauchySeq,hg⟩

theorem form_limit_unique {x : H} {c d : ℝ} (hc : FormLimit q x c) (hd : FormLimit q x d) :
    c = d := by
  obtain ⟨v,hv,rfl⟩ := (form_limit_iff q x c).mp hc
  obtain ⟨w,hw,rfl⟩ := (form_limit_iff q x d).mp hd
  rw [form_map_injective q (hv.trans hw.symm)]

theorem form_limit_extends {x : H} (hx : x ∈ q.domain) : FormLimit q x (q.value x) := by
  obtain ⟨v,rfl⟩ := core_preimage q hx
  exact (form_limit_iff _ _ _).mpr ⟨_,form_map_lift q v,form_lift_sq q v⟩

theorem form_limit_lower {b : ℝ} (hb : ∀ y ∈ q.domain, b*‖y‖^2 ≤ q.value y)
    {x : H} {c : ℝ} (hc : FormLimit q x c) : b*‖x‖^2 ≤ c := by
  obtain ⟨v,rfl,rfl⟩ := (form_limit_iff q x c).mp hc
  exact form_map_lower q hb v

theorem closed_form_complete {u : ℕ → H}
    (hu : ∀ n, ∃ c, FormLimit q (u n) c)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∃ c,
      FormLimit q (u n-u m) c ∧ c < ε) :
    ∃ x : H, (∃ c, FormLimit q x c) ∧ Tendsto u atTop (𝓝 x) ∧
      ∃ b : ℕ → ℝ, (∀ n, FormLimit q (u n-x) (b n)) ∧ Tendsto b atTop (𝓝 0) := by
  have hx (n : ℕ) : ∃ v, formMap q v = u n := by
    obtain ⟨c,hc⟩ := hu n
    obtain ⟨v,hv,_⟩ := (form_limit_iff q _ _).mp hc
    exact ⟨v,hv⟩
  choose v hv using hx
  have hh : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc (ε^2) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    obtain ⟨c,hd,he⟩ := hN n hn m hm
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [dist_eq_norm]
    exact (form_limit_unique q ((form_limit_iff q _ _).mpr
      ⟨v n-v m,by rw [map_sub,hv,hv],rfl⟩) hd).trans_lt he
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hh
  refine ⟨formMap q w,⟨_,(form_limit_iff q _ _).mpr ⟨w,rfl,rfl⟩⟩,?_,
    fun n => ‖v n-w‖^2,fun n => (form_limit_iff q _ _).mpr
      ⟨v n-w,by rw [map_sub,hv],rfl⟩,?_⟩
  · simpa only [Function.comp_def,hv] using ((formMap q).continuous.tendsto w).comp hw
  simpa using (hw.sub_const w).norm.pow 2

end
end Stability
