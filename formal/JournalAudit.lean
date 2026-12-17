import JournalProblem
import Stability.TensorAudit

/-!
Prove that the independent statement using MS (2.2)-(2.9) and the two
CDFMT forms has the claimed sharp threshold. The only input from the
solution is Stability.audited_source_model. The comparison itself uses
the five Contact predicates and the definitions making them up.
-/
namespace JournalAudit
open Journal MeasureTheory Set Real
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000

variable {D : Type} [MeasureSpace D]

lemma fourier_iff (n : ℕ) (d : D → D → ℝ) (U : Transform D) :
    Fourier n d U ↔ Contact.unitaryFourier n d U := by
  have h : 0 < (2*π)^n := by positivity
  let c := √(((2*π)⁻¹)^n)
  have hc : 0 < c := by unfold c; positivity
  have eq : c^2 * (2*π)^n = 1 := by
    unfold c
    rw [Real.sq_sqrt (by positivity),inv_pow,inv_mul_cancel₀ h.ne']
  have exponent (x p : D) : -Complex.I * (d x p : ℂ) = (↑(-d x p) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg,neg_mul,neg_mul,mul_comm]
  constructor
  · rintro ⟨k,hk,hk',hu⟩
    have hsq : k^2 = c^2 := mul_right_cancel₀ h.ne' (hk'.trans eq.symm)
    have he : k = c := by nlinarith
    intro f hf
    simpa only [he, exponent] using hu f hf
  intro hu
  refine ⟨c,hc,eq,?_⟩
  intro f hf
  simpa only [exponent] using hu f hf

lemma coordinates_iff {U : Transform D} {w : D → ℝ} {A : Wave D → Prop}
    (hc : Contact.coordinates U w A) (f : Wave D) :
    Sob U w f ↔ ∃ x, Contact.bessel U w f x := by
  refine (hc.1 f).trans ⟨fun h => h.exists, ?_⟩
  rintro ⟨x,hx⟩
  refine ⟨x,hx,?_⟩
  intro y hy
  apply Lp.ext
  filter_upwards [hy,hx] with p h1 h2
  exact h1.trans h2.symm

/-- Identify membership in the completed position tensor span, with no
assumed tensor factorization of the two-coordinate wave. -/
lemma tensor_iff {U : Transform D} {T : Transform (D × D)} {w : D → ℝ} {W : D × D → ℝ}
    {A : Wave D → Prop} {B : Wave (D × D) → Prop}
    (ht : Contact.tensorSpace U T w W A B) {S : Wave D → Prop}
    (hs : ∀ f, S f ↔ A f ∧ Sob U w f) (h : Wave (D × D)) :
    tensor S T W h ↔ B h ∧ Sob T W h := by
  obtain ⟨hu,hT,_,_,_,dense⟩ := ht
  have gen :
      {v | ∃ (f g : Wave D) (u : Wave (D × D)), S f ∧ S g ∧
        Contact.simpleTensor f g u ∧ Contact.bessel T W u v} =
      {z | ∃ f g u x y, A f ∧ A g ∧ Contact.bessel U w f x ∧ Contact.bessel U w g y ∧
        Contact.simpleTensor f g u ∧ Contact.bessel T W u z} := by
    ext v
    constructor
    · rintro ⟨f,g,u,hf,hg,he,hb⟩
      obtain ⟨af,wf⟩ := (hs f).mp hf
      obtain ⟨ag,wg⟩ := (hs g).mp hg
      obtain ⟨x,hx⟩ := (coordinates_iff hu f).mp wf
      obtain ⟨y,hy⟩ := (coordinates_iff hu g).mp wg
      exact ⟨f,g,u,x,y,af,ag,hx,hy,he,hb⟩
    rintro ⟨f,g,u,x,y,af,ag,hx,hy,he,hb⟩
    exact ⟨f,g,u,(hs f).mpr ⟨af,(coordinates_iff hu f).mpr ⟨x,hx⟩⟩,
      (hs g).mpr ⟨ag,(coordinates_iff hu g).mpr ⟨y,hy⟩⟩,he,hb⟩
  rw [← gen] at dense
  change (∃ z, Contact.bessel T W h z ∧ z ∈ closure (Submodule.span ℂ
    {v | ∃ (f g : Wave D) (u : Wave (D × D)), S f ∧ S g ∧
      Contact.simpleTensor f g u ∧ Contact.bessel T W u v} : Set (Wave (D × D)))) ↔ _
  rw [dense,coordinates_iff hT]
  constructor
  · rintro ⟨z,hz,hB⟩
    exact ⟨(hT.2.2.1 h z hz).1.mpr hB,z,hz⟩
  rintro ⟨hB,z,hz⟩
  exact ⟨z,hz,(hT.2.2.1 h z hz).1.mp hB⟩

variable {A : Transform V} {B : Transform P} {C : Transform Q} {T : Transform X}

lemma maps (h : transforms A B C T) :
    Contact.unitaryFourier 3 (fun x p : V => ⟪x,p⟫) A ∧
    Contact.unitaryFourier 6 Contact.dot6 B ∧
    Contact.unitaryFourier 9 Contact.dot9 C ∧
    Contact.unitaryFourier 12 Contact.dot12 T :=
  ⟨(fourier_iff _ _ _).mp h.1, (fourier_iff _ _ _).mp h.2.1,
    (fourier_iff _ _ _).mp h.2.2.1,(fourier_iff _ _ _).mp h.2.2.2⟩

lemma regular_iff (tensors : Contact.TensorEquivalence) (h : transforms A B C T)
    (φ : Wave X) : regular A B T φ ↔
      Contact.fermion4 φ ∧ Sob T (Contact.weight .particles) φ := by
  obtain ⟨ha,hb,_,ht⟩ := maps h
  obtain ⟨t₁,_,t₂⟩ := tensors A B T ha hb ht
  have first (f : Wave V) : Sob A w₁ f ↔ True ∧ Sob A Contact.oneWeight f :=
    ⟨fun k => ⟨trivial,k⟩,And.right⟩
  have pair_iff (f : Wave P) : pair A B f ↔ Contact.fermion3 f ∧ Sob B Contact.bothWeight f :=
    and_congr Iff.rfl ((tensor_iff t₁ first f).trans
      ⟨And.right,fun k => ⟨trivial,k⟩⟩)
  have weight : (fun p : X => w₂ p.1 * w₂ p.2) = Contact.weight .particles := by
    funext p
    rcases p with ⟨⟨x,y⟩,z,k⟩
    simp only [w₂,w₁,Contact.weight,mul_assoc]
  unfold regular
  rw [weight]
  exact tensor_iff t₂ pair_iff φ

lemma shifted_eq (m μ : ℝ) : shifted m μ = fun p => Contact.free4 m p + μ := by
  funext p
  simp only [shifted,Contact.free4,div_eq_mul_inv,mul_comm m⁻¹]

/-- Expand the alternating sum, including the two negative contacts. -/
lemma potential_eq (m μ : ℝ) (v : Wave Q) (p : X) :
    potential m μ v p =
    (Contact.c11 v p - Contact.c12 v p - Contact.c21 v p + Contact.c22 v p) /
      (Contact.free4 m p + μ : ℝ) := by
  simp [potential,shifted_eq,trace,atLabel,Contact.c11,Contact.c12,Contact.c21,Contact.c22,
    div_eq_mul_inv]
  ring

lemma kinetic_eq (m μ : ℝ) (v : Wave X) : kinetic m μ v = Contact.kinetic4 m μ v := by
  funext p
  unfold kinetic
  rw [shifted_eq]
  rfl

lemma first_eq (m μ : ℝ) (v : Wave Q) :
    off m μ v true false = Contact.exchange4 m μ v Contact.c21 := by
  funext p
  unfold off
  rw [shifted_eq]
  rfl

lemma second_eq (m μ : ℝ) (v : Wave Q) :
    off m μ v false true = Contact.exchange4 m μ v Contact.c12 := by
  funext p
  unfold off
  rw [shifted_eq]
  rfl

lemma disjoint_eq (m μ : ℝ) (v : Wave Q) :
    off m μ v true true = Contact.exchange4 m μ v Contact.c22 := by
  funext p
  unfold off
  rw [shifted_eq]
  rfl

/-- Equality of energy graphs for every wave at the same mass, auxiliary
shift and coupling. No sign assumption on the form or the coupling. -/
theorem four_eq (tensors : Contact.TensorEquivalence) (h : transforms A B C T)
    (m μ γ : ℝ) :
    MSForm A B C T m μ γ = Contact.position4 T C .particles m μ γ := by
  funext ψ e
  apply propext
  unfold MSForm admissible Contact.position4 Contact.split4 Contact.charge4
  simp only [regular_iff tensors h,potential_eq,kinetic_eq,first_eq,second_eq,disjoint_eq,
    sub_eq_add_neg]
  constructor
  · rintro ⟨φ,ξ,⟨hψ,⟨hφ,hw⟩,hd,hg⟩,he⟩
    exact ⟨hψ,φ,ξ,hφ,hw,hd,hg,he⟩
  rintro ⟨hψ,φ,ξ,hφ,hw,hd,hg,he⟩
  exact ⟨φ,ξ,⟨hψ,⟨hφ,hw⟩,hd,hg⟩,he⟩

lemma relative_split (m s : ℝ) (ψ φ : Wave P) (ξ : Wave V) :
    (∀ᵐ p : P, ψ p = φ p + ((symbol m p + s : ℝ) : ℂ)⁻¹ * (ξ p.2 - ξ p.1)) ↔
    φ =ᵐ[volume] Contact.regular3 m s ψ ξ := by
  have e (p : P) : (ψ p = φ p + ((symbol m p + s : ℝ) : ℂ)⁻¹ * (ξ p.2 - ξ p.1)) ↔
      φ p = Contact.regular3 m s ψ ξ p := by
    unfold Contact.regular3
    rw [eq_sub_iff_add_eq,div_eq_mul_inv,mul_comm (_ : ℂ)⁻¹]
    exact eq_comm
  exact Filter.eventually_congr (Filter.Eventually.of_forall e)

lemma diag3_eq (m s η : ℝ) (v : Wave V) :
    diag3 m s η v = Contact.diagonal3 m s η v := by
  funext p
  exact mul_comm _ _

lemma off3_eq (m s : ℝ) (v : Wave V) :
    off3 m s v = Contact.exchange3 m s v := by
  funext p
  unfold Contact.exchange3
  rw [div_eq_mul_inv]
  rfl

/-- Equality of the two relative particle graphs, with the coupling in CDFMT units. -/
theorem three_eq (A : Transform V) (B : Transform P) (m s η : ℝ) :
    CDFMTForm A B m s η = Contact.position3 B A m s η := by
  funext ψ e
  apply propext
  unfold CDFMTForm relative Contact.position3
  simp only [G,relative_split,diag3_eq,off3_eq]
  simp only [mul_sub,add_sub_assoc]
  constructor
  · rintro ⟨φ,ξ,⟨hψ,hφ,hw,hd,hg⟩,he⟩
    exact ⟨hψ,φ,ξ,hφ,hd,hw,hg,he⟩
  rintro ⟨hψ,φ,ξ,hφ,hd,hw,hg,he⟩
  exact ⟨φ,ξ,⟨hψ,hφ,hw,hd,hg⟩,he⟩

lemma finite (valid : Contact.WellDefined) (unitary : Contact.FourierEquivalence)
    (tensors : Contact.TensorEquivalence) : Journal.Finite := by
  intro A B C T h m μ hm hμ
  constructor
  case right =>
    intro ψ φ ξ η input
    obtain ⟨hψ,_,hw,hξ,hg⟩ := input
    obtain ⟨ha,hb,_,_⟩ := maps h
    have antiB := ((unitary.2.2.2.2 m μ η hm hμ).2 B A hb ha).1
    have split := (relative_split m μ (B ψ) (B φ) (A ξ)).mp hg
    have hv : Contact.inputs3 m μ (B ψ) (A ξ) := by
      refine ⟨(antiB ψ).mp hψ,hξ,?_⟩
      apply Integrable.congr hw
      filter_upwards [split] with p hp
      rw [hp]
    obtain ⟨hk,_,hd,ex,he,_⟩ := (valid m μ μ η hm hμ hμ).1.1 (B ψ) (A ξ) hv
    rw [diag3_eq,off3_eq]
    refine ⟨Integrable.congr hk ?_,hd,ex,he⟩
    filter_upwards [split] with p hp
    rw [hp]
    rfl
  intro ψ φ ξ input
  obtain ⟨_,reg,hξ,_⟩ := input
  obtain ⟨hφ,hw⟩ := (regular_iff tensors h φ).mp reg
  obtain ⟨_,_,hc,ht⟩ := maps h
  have antiT := ((unitary.2.2.2.2 m μ 0 hm hμ).1 T C ht hc .particles).1
  have hv : Contact.inputs4 .particles (T φ) (C ξ) := ⟨(antiT φ).mp hφ,hw,hξ⟩
  obtain ⟨hk,hd,ex,_⟩ := ((valid m μ μ 0 hm hμ hμ).2.1 .particles).1 (T φ) (C ξ) hv
  rw [kinetic_eq]
  refine ⟨hk,hd,?_⟩
  intro i j hij
  cases i <;> cases j
  · simp at hij
  · rw [second_eq]
    exact ex _ (by simp)
  · rw [first_eq]
    exact ex _ (by simp)
  · rw [disjoint_eq]
    exact ex _ (by simp)

lemma bounded_iff (F : Wave D → ℝ → Prop) : bounded F ↔ Contact.stable F := by
  constructor
  · rintro ⟨b,l⟩
    refine ⟨b,?_⟩
    rintro e ⟨ψ,hψ,h⟩
    exact l ψ e hψ h
  rintro ⟨b,l⟩
  exact ⟨b,fun ψ e hψ h =>
    l (show e ∈ {r | ∃ x, ‖x‖ = 1 ∧ F x r} from ⟨ψ,hψ,h⟩)⟩

lemma sharp (valid : Contact.WellDefined) (criterion : Contact.Threshold)
    (unitary : Contact.FourierEquivalence) (tensors : Contact.TensorEquivalence) :
    Journal.Sharp := by
  obtain ⟨α,hα,unique,lo,hi,compare⟩ := criterion
  obtain ⟨⟨T₀,ht₀,_⟩,⟨C₀,hc₀,_⟩,⟨B₀,hb₀,_⟩,⟨A₀,ha₀,_⟩,transport⟩ := unitary
  refine ⟨⟨A₀,B₀,C₀,T₀,(fourier_iff _ _ _).mpr ha₀,(fourier_iff _ _ _).mpr hb₀,
      (fourier_iff _ _ _).mpr hc₀,(fourier_iff _ _ _).mpr ht₀⟩,
    α,fun r => ⟨unique r,fun eq => eq.symm ▸ hα⟩,lo,hi,?_⟩
  intro A B C T h m μ s t γ η ζ hm hμ hs ht
  obtain ⟨hA,hB,hC,hT⟩ := maps h
  have hmi : 0 < 1/m := one_div_pos.mpr hm
  have test₄ := (transport m μ γ hm hμ).1 T C hT hC .particles
  have test₃ := (transport m s η hm hs).2 B A hB hA
  have test₃' := (transport (1/m) t ζ hmi ht).2 B A hB hA
  obtain ⟨iff₄,_,iff₃,_,est,drop,_⟩ := compare m μ s t γ η ζ hm hμ hs ht .particles
  have interval : max m (1/m) ≤ α ↔ 1/α ≤ m ∧ m ≤ α := by
    rw [max_le_iff,and_comm,div_le_iff₀ hm,div_le_iff₀ hα.1,mul_comm m α]
  dsimp only
  rw [four_eq tensors h,three_eq,three_eq]
  obtain ⟨_,graph,_,bounds,four,collapse⟩ := test₄
  have three := (bounded_iff _).trans test₃.2.2.2.2.1
  have three' := (bounded_iff _).trans test₃'.2.2.2.2.1
  refine ⟨?_,(bounded_iff _).trans (four.trans (iff₄.trans interval.symm)),
    (bounded_iff _).trans (four.trans (iff₃.trans (and_congr three three').symm)),
    ?_,?_⟩
  · obtain ⟨ψ,e,hn,he⟩ := ((valid m μ μ γ hm hμ hμ).2.1 .particles).2.2.2.1
    refine ⟨T.symm ψ,e,by simpa using hn,(graph _ _).mpr ?_⟩
    simpa using he
  · intro inside
    rw [neg_mul] at est
    exact (bounds _).mpr (est (interval.mp inside))
  intro outside
  apply collapse.mpr
  apply drop
  by_contra! bad
  exact (not_le.mpr outside) (interval.mpr bad)

/-- A theorem over the standalone, literal tensor-product transcription alone. -/
theorem verified : Journal.Finite ∧ Journal.Sharp := by
  obtain ⟨⟨⟨⟨valid,criterion⟩,_⟩,unitary⟩,tensors⟩ := Stability.audited_source_model
  exact ⟨finite valid unitary tensors, sharp valid criterion unitary tensors⟩

#check JournalAudit.verified
#print axioms JournalAudit.verified

end
end JournalAudit
