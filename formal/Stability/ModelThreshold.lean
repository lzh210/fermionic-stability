import Stability.ModelGraphFour
import Stability.ModelGraphThree

/-! A proof of the independently stated physical threshold. Every bound and collapse assertion here uses actual L² norms. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

variable {α : ℝ}

theorem source_score {m : ℝ} (hm : 0 < m) :
    trimerScore m = trimerLambda (1/(m+1)) := by
  have hd : 1 - (1/(m+1))^2 = m*(m+2)/(m+1)^2 := by
    field_simp
    ring
  have he : 1/(m+1)/√(1 - (1/(m+1))^2) = 1/√(m*(m+2)) := by
    rw [hd,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    field_simp
  rw [trimerScore,trimerLambda,he]
  congr 1
  field_simp

theorem source_critical (α : ℝ) : critical α ↔ CriticalRatio α := by
  by_cases h : 0 < α
  · rw [critical,CriticalRatio,source_score (by positivity : 0 < 1/α),
      show 1/(1/α+1) = α/(1+α) by field_simp]
  simp [critical,CriticalRatio,h]

lemma contact_normalized {r : ℝ} (h : 0 ≤ r) (he : r^2 = 1) : r=1 := by
  simpa only [Real.sqrt_sq h,Real.sqrt_one] using congrArg Real.sqrt he

lemma contact_bounded {D : Type} [MeasureSpace D] {F : L D → ℝ → Prop} {C : ℝ}
    (h : lower F C) : stable F := by
  refine ⟨C,?_⟩
  rintro e ⟨ψ,hψ,hg⟩
  simpa only [hψ,one_pow,mul_one] using h _ _ hg

lemma contact_unbounded {D : Type} [MeasureSpace D] {F : L D → ℝ → Prop}
    (h : Contact.collapse F) : ¬ stable F := by
  rintro ⟨b,hb⟩
  obtain ⟨ψ,e,hn,hf,he⟩ := h b
  exact he.not_ge (hb (show e ∈ {x : ℝ | ∃ u, ‖u‖=1 ∧ F u x} from ⟨_,hn,hf⟩))

theorem contact_collapse_four (h : CriticalRatio α) (Q : MSPoint)
    (ho : Q.m ∉ Icc (1/α) α) (γ : ℝ) (w : Regularity) :
    Contact.collapse (form4 w Q.m Q.μ γ) := by
  intro b
  obtain ⟨u,hd,hn,he⟩ := ms_pure_unbounded h Q ho γ b
  have hw : MSWeighted (Contact.weight w) 0 u :=
    ⟨hd.fermionic,hd.measurable,by simp,hd.charge⟩
  obtain ⟨ψ,hv,hf⟩ := contact_make_four Q γ hw
  exact ⟨ψ,_,contact_normalized (norm_nonneg ψ) (hv.trans hn),hf,he⟩

theorem contact_collapse_three (h : CriticalRatio α) (Q : MSPoint)
    (ho : Q.m < 1/α) (η : ℝ) : Contact.collapse (form3 Q.m Q.μ η) := by
  intro b
  obtain ⟨f,u,hd,hn,he⟩ := cdf_unbounded h ho η b
  obtain ⟨ψ,hv,hf⟩ := contact_make_three Q η hd
  exact ⟨ψ,_,contact_normalized (norm_nonneg ψ) (hv.trans hn),hf,he⟩

theorem contact_stable_four (Q : MSPoint) (γ : ℝ) (w : Regularity) :
    stable (form4 w Q.m Q.μ γ) ↔ MSStable Q γ := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  constructor
  · intro hs
    exact (ms_stability_iff h Q γ).mpr (by_contra fun ho =>
      contact_unbounded (contact_collapse_four h Q ho γ w) hs)
  rintro ⟨b,hb⟩
  exact contact_bounded ((contact_lower_four Q w γ b).mpr hb)

theorem contact_stable_three (Q : MSPoint) (η : ℝ) :
    stable (form3 Q.m Q.μ η) ↔ CDFStable Q η := by
  obtain ⟨α,h,_⟩ := critical_ratio_unique
  constructor
  · intro hs
    exact (cdf_stable_iff h Q η).mpr (le_of_not_gt fun ho =>
      contact_unbounded (contact_collapse_three h Q ho η) hs)
  rintro ⟨b,hb⟩
  exact contact_bounded ((contact_lower_three Q η b).mpr hb)

theorem contact_threshold : Contact.Threshold := by
  obtain ⟨α,ha,hu⟩ := critical_ratio_unique
  obtain ⟨hl,hr⟩ := critical_ratio_bracket ha
  refine ⟨α,(source_critical α).mpr ha,fun β h => hu β ((source_critical β).mp h),
    by norm_num at hl ⊢; exact hl,by norm_num at hr ⊢; exact hr,?_⟩
  intro m μ s t γ η ζ hm hμ hs ht w
  let P : MSPoint := ⟨m,μ,hm,hμ⟩
  let Q : MSPoint := ⟨m,s,hm,hs⟩
  let R : MSPoint := ⟨1/m,t,by positivity,ht⟩
  have e₄ := contact_stable_four P γ w
  have e₃ := contact_stable_three Q η
  have e₃' := contact_stable_three R ζ
  refine ⟨e₄.trans (ms_stability_iff ha P γ),e₃.trans (cdf_stable_iff ha Q η),
    e₄.trans ((original_forms_iff P Q R rfl rfl γ η ζ).trans (and_congr e₃.symm e₃'.symm)),
    fun hp => e₄.trans ((original_forms_heavy P Q hp rfl γ η).trans e₃.symm),
    fun hi => (contact_lower_four P w γ _).mpr (ms_lower (Q:=P) ha hi γ),
    fun ho => contact_collapse_four ha P ?_ γ w,fun ho => contact_collapse_three ha Q ho η⟩
  exact fun hi => ho.elim (fun h => h.not_ge hi.1) (fun h => h.not_ge hi.2)

end
end Stability

