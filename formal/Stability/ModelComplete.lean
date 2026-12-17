import Stability.ModelLimit

/-! Completeness and uniqueness of the completed energy in the particle space. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {D : Type} [MeasureSpace D] {F : L D → ℝ → Prop}
    {S : Submodule ℂ (L D)} [CompleteSpace S] {B : Submodule ℂ S}
    {q : FormCore S} {b s : ℝ} (h : SourceCore F S B q b s)

def sourceMap (q : FormCore S) : FormSpace q →L[ℂ] L D := S.subtypeL.comp (formMap q)

lemma source_map_injective (q : FormCore S) : Function.Injective (sourceMap q) :=
  fun _ _ he => form_map_injective q (Subtype.ext he)

include h

lemma source_image (v : FormSpace q) (e : ℝ) : completed F (sourceMap q v) e ↔
    ‖v‖^2=b*e+s*‖sourceMap q v‖^2 := by
  rw [source_completion h]
  constructor
  · rintro ⟨w,hw,he⟩
    rw [source_map_injective q hw] at he
    exact he
  exact fun he => ⟨v,rfl,he⟩

lemma source_image_exists (v : FormSpace q) : ∃ e, completed F (sourceMap q v) e := by
  refine ⟨(‖v‖^2-s*‖sourceMap q v‖^2)/b,(source_image h v _).mpr ?_⟩
  rw [mul_div_cancel₀ _ h.pos.ne',sub_add_cancel]

lemma source_completed_single {x : L D} {e f : ℝ}
    (hx : completed F x e) (hy : completed F x f) : e = f := by
  obtain ⟨v,rfl,he⟩ := (source_completion h x e).mp hx
  exact mul_left_cancel₀ h.pos.ne' (add_right_cancel (he.symm.trans
    ((source_image h v f).mp hy)))

lemma source_completed_diff {v : ℕ → FormSpace q} {u : ℕ → L D}
    (hv : ∀ n, sourceMap q (v n)=u n) (hu : CauchySeq u) :
    differences (completed F) u ↔ CauchySeq v := by
  have he (n m : ℕ) (d : ℝ) : completed F (u n-u m) d ↔
      ‖v n-v m‖^2=b*d+s*‖u n-u m‖^2 := by
    simpa only [map_sub,hv] using source_image h (v n-v m) d
  rw [audit_differences h.pos hu _ he,two_index_zero (fun n m => ‖v n-v m‖^2)]
  simp only [abs_of_nonneg (sq_nonneg (_ : ℝ)),← dist_eq_norm]
  constructor
  · intro hf
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hp
    obtain ⟨N,hN⟩ := hf (ε^2) (sq_pos_of_pos hp)
    exact ⟨N,fun n hn m hm => (sq_lt_sq₀ dist_nonneg hp.le).mp (hN n hn m hm)⟩
  intro hf ε hp
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf _ (sqrt_pos_of_pos hp)
  exact ⟨N,fun n hn m hm => by
    simpa only [Real.sq_sqrt hp.le] using
      pow_lt_pow_left₀ (hN n hn m hm) dist_nonneg (by decide : 2 ≠ 0)⟩

theorem source_form_complete : formComplete (completed F) := by
  intro u a ha hu hd
  choose v hv he using fun n => (source_completion h _ _).mp (ha n)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete ((source_completed_diff h hv hu).mp hd)
  let x := sourceMap q w
  have ht : Tendsto u atTop (𝓝 x) :=
    (((sourceMap q).continuous.tendsto w).comp hw).congr fun n => hv n
  obtain ⟨e,hf⟩ := source_image_exists h w
  have he' := hw.norm.pow 2
  rw [(source_image h w e).mp hf] at he'
  refine ⟨x,e,hf,ht,(audit_energy_limit (s:=s) (c:=fun n => ‖v n‖^2)
    h.pos ht he).mpr he',?_⟩
  choose d hd' using fun n => source_image_exists h (v n-w)
  have hd'' (n) : completed F (u n-x) (d n) := by
    have hh : sourceMap q (v n) = u n := hv n
    simpa only [map_sub,hh,x] using hd' n
  have hk (n) : ‖v n-w‖^2=b*d n+s*‖u n-x‖^2 := by
    have hh : sourceMap q (v n) = u n := hv n
    simpa only [map_sub,hh,x] using (source_image h _ _).mp (hd' n)
  refine ⟨d,hd'',(audit_energy_limit (s:=s) (c:=fun n => ‖v n-w‖^2)
    h.pos (ht.sub_const x) hk).mpr ?_⟩
  simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    (hw.sub_const w).norm.pow 2

theorem source_completed_idem : completed (completed F)=completed F := by
  funext x e
  apply propext
  constructor
  · rintro ⟨u,a,ha,ht,hd,he⟩
    obtain ⟨y,f,hf,hy,ht',_⟩ := source_form_complete h u a ha ht.cauchySeq hd
    rwa [tendsto_nhds_unique ht hy,tendsto_nhds_unique he ht']
  intro hx
  refine ⟨fun _ => x,fun _ => e,fun _ => hx,tendsto_const_nhds,?_,tendsto_const_nhds⟩
  have hz : completed F 0 0 := by
    simpa using (source_image h 0 0).mpr (by simp)
  intro ε hp
  exact ⟨0,fun _ _ _ _ => ⟨0,by rwa [sub_self],by rwa [abs_zero]⟩⟩


theorem source_proper {A : L D → Prop} (ha : ∀ x, x ∈ S ↔ A x)
    (hi : properForm F A) : properForm (completed F) A := by
  refine ⟨?_,?_,fun _ _ _ => source_completed_single h,?_,?_⟩
  · apply Subset.antisymm
    · exact closure_minimal (t:={x | A x}) (fun x ⟨_,hx⟩ =>
        (ha _).mp (source_completed_sector h hx)) (by
          rw [show {x | A x}=(S : Set (L D)) from Set.ext fun x => (ha x).symm]
          exact h.closed)
    rw [← hi.1]
    exact closure_mono fun _ ⟨e,he⟩ => ⟨e,source_extends h he⟩
  · obtain ⟨x,e,hx,he⟩ := hi.2.1
    exact ⟨x,e,hx,source_extends h he⟩
  · intro x e he z
    obtain ⟨v,hv,hf⟩ := (source_completion h x e).mp he
    refine (source_completion h _ _).mpr ⟨z • v,?_,?_⟩
    · change sourceMap q (z • v) = _
      rw [map_smul]
      exact congrArg (z • ·) hv
    rw [norm_smul,norm_smul,mul_pow,mul_pow,hf]
    ring
  intro x y e f he hf
  obtain ⟨v,hv,he'⟩ := (source_completion h x e).mp he
  obtain ⟨w,hw,hf'⟩ := (source_completion h y f).mp hf
  change sourceMap q v=x at hv
  change sourceMap q w=y at hw
  obtain ⟨c,hc⟩ := source_image_exists h (v+w)
  obtain ⟨d,hd⟩ := source_image_exists h (v-w)
  have hc' := (source_image h _ _).mp hc
  have hd' := (source_image h _ _).mp hd
  rw [map_add,hv,hw] at hc hc'
  rw [map_sub,hv,hw] at hd hd'
  refine ⟨c,d,hc,hd,mul_left_cancel₀ h.pos.ne' ?_⟩
  have hy := congrArg (fun t : ℝ => s*t) (parallelogram_law_with_norm ℂ x y)
  linarith only [hy,parallelogram_law_with_norm ℂ v w,he',hf',hc',hd']


end
end Stability

