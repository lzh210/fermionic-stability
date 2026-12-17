import Stability.TensorTotal
import Stability.TrioSpace
import Stability.FermionHilbert

/-! Density of products of antisymmetric pairs in the two-species fermionic space. -/
open Real Set MeasureTheory Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 730000


open Contact

def pairPull : L Z ≃ₗᵢ[ℂ] L Z :=
  measurePull (j:=MeasurableEquiv.prodComm) trio_preserving
def pairLeft : L X ≃ₗᵢ[ℂ] L X :=
  measurePull (j:=MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Z)) preserving_heavy
def pairRight : L X ≃ₗᵢ[ℂ] L X :=
  measurePull (j:=(MeasurableEquiv.refl Z).prodCongr MeasurableEquiv.prodComm) preserving_light

lemma pair_pull_ae (f : L Z) : pairPull f =ᵐ[volume] (fun x => f x.swap) := by
  unfold pairPull
  exact measure_pull_ae (j:=(MeasurableEquiv.prodComm : Z ≃ᵐ Z)) trio_preserving f

lemma pair_pull_twice (f : L Z) : pairPull (pairPull f)=f := by
  apply Lp.ext
  filter_upwards [pair_pull_ae (pairPull f),trio_preserving.quasiMeasurePreserving.ae
    (pair_pull_ae f)] with p hp h
  rw [hp,h,Prod.swap_swap]

lemma pair_anti_iff (f : L Z) : fermion3 f ↔ pairPull f = -f := by
  rw [← show f ∈ trioSub ↔ fermion3 f from mem_trio_iff f]
  change pairPull f+f=0 ↔ _
  exact add_eq_zero_iff_eq_neg

lemma pair_both_iff (u : L X) :
    fermion4 u ↔ pairLeft u = -u ∧ pairRight u = -u := by
  rw [← show u ∈ fermionSub ↔ fermion4 u from mem_fermion_iff u]
  change pairLeft u+u=0 ∧ pairRight u+u=0 ↔ _
  rw [add_eq_zero_iff_eq_neg,add_eq_zero_iff_eq_neg]

lemma tensor_left_pull (f g : L Z) :
    pairLeft (tensorPair f g) = tensorPair (pairPull f) g := by
  have he := measure_pull_ae (j:=MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Z))
    preserving_heavy (tensorPair f g)
  apply Lp.ext
  filter_upwards [he,preserving_heavy.quasiMeasurePreserving.ae (tensor_pair_ae f g),
    tensor_pair_ae (pairPull f) g, Measure.quasiMeasurePreserving_fst.ae (pair_pull_ae f)]
    with p ha hb hc hd
  exact (ha.trans hb).trans (by rw [hc,hd]; rfl)

lemma tensor_right_pull (f g : L Z) :
    pairRight (tensorPair f g) = tensorPair f (pairPull g) := by
  have he := measure_pull_ae (j:=(MeasurableEquiv.refl Z).prodCongr MeasurableEquiv.prodComm)
    preserving_light (tensorPair f g)
  apply Lp.ext
  filter_upwards [he,preserving_light.quasiMeasurePreserving.ae (tensor_pair_ae f g),
    tensor_pair_ae f (pairPull g), Measure.quasiMeasurePreserving_snd.ae (pair_pull_ae g)]
    with p ha hb hc hd
  exact (ha.trans hb).trans (by rw [hc,hd]; rfl)

lemma tensor_in_sector {f g : L Z} (hf : fermion3 f) (hg : fermion3 g) :
    fermion4 (tensorPair f g) := by
  rw [pair_both_iff,tensor_left_pull,tensor_right_pull,(pair_anti_iff f).mp hf,
    (pair_anti_iff g).mp hg]
  constructor
  · apply Lp.ext
    filter_upwards [tensor_pair_ae (-f) g,tensor_pair_ae f g,
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_neg f),Lp.coeFn_neg (tensorPair f g)]
      with z ha hb hc hd
    rw [ha,hd,Pi.neg_apply,hb,hc,Pi.neg_apply,neg_mul]
  apply Lp.ext
  filter_upwards [tensor_pair_ae f (-g),tensor_pair_ae f g,
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_neg g),Lp.coeFn_neg (tensorPair f g)]
    with z ha hb hc hd
  rw [ha,hd,Pi.neg_apply,hb,hc,Pi.neg_apply,mul_neg]

lemma tensor_anti_total {T : L X ≃ₗᵢ[ℂ] L X} (ht : unitaryFourier 12 dot12 T)
    (u : L X) (h : fermion4 u)
    (ho : ∀ f g, fermion3 f → fermion3 g → ⟪tensorPair f g,u⟫=0) : u=0 := by
  obtain ⟨hl,hr⟩ := (pair_both_iff u).mp h
  have hs (f : L Z) : fermion3 (f-pairPull f) := by
    rw [pair_anti_iff,map_sub,pair_pull_twice,neg_sub]
  have ha (L : Contact.L X ≃ₗᵢ[ℂ] Contact.L X) (he : L u = -u) (w : Contact.L X) :
      ⟪w-L w,u⟫ = 2*⟪w,u⟫ := by
    have hx := L.inner_map_map w u
    rw [he,inner_neg_right] at hx
    rw [inner_sub_left,neg_eq_iff_eq_neg.mp hx]
    ring
  apply tensor_total (d:=dot6) ht (by intro p; unfold dot6; fun_prop)
  intro f g
  have hx := ho _ _ (hs f) (hs g)
  rw [tensor_pair_sub_left,← tensor_left_pull,ha _ hl,tensor_pair_sub_right,
    ← tensor_right_pull,ha _ hr] at hx
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num))).resolve_left (by norm_num)

end
end Stability

