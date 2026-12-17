import Stability.ResponseNorm

/-! The adverse single exchange is quadratic on its full domain.
We use a one-parameter identity to avoid extending the domain by
completion in the variational argument. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

variable {c m : ℝ} {f g : Momentum → ℂ}

lemma odd_absolute (hc : 0 < c) (hc' : c < 1) (hm : 0 ≤ m) (hu : SingleDomain f) :
    Integrable (kernelForm (oddSingle c m) f) (volume.prod volume) := by
  have hi := (single_abs_bound hc hc' hm hu).1
  have hj := physical_absolute hc hc' hm hu
  apply ((hi.sub hj).div_const 2).congr
  filter_upwards with p
  simp only [kernelForm,oddSingle,reflectedKernel,physicalSingle,inversion_apply,Pi.sub_apply,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
  ring

lemma kernel_quadratic {X : Type*} (K : X × X → ℝ) (u v : X → ℂ) (t : ℝ) :
    kernelForm K (u+t • v) = (1-t) • kernelForm K u +
      t • kernelForm K (u+v) + (t^2-t) • kernelForm K v := by
  funext p
  simp only [kernelForm,Pi.add_apply,Pi.smul_apply,Complex.real_smul,map_add,map_mul,
    Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
  ring

theorem form_quadratic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℂ} {K : X × X → ℝ}
    (hi : Integrable (kernelForm K u) (μ.prod μ))
    (hj : Integrable (kernelForm K v) (μ.prod μ))
    (hk : Integrable (kernelForm K (u+v)) (μ.prod μ)) (t : ℝ) :
    formValue μ K (u+t • v) = (1-t)*formValue μ K u +
      t*formValue μ K (u+v) + (t^2-t)*formValue μ K v := by
  rw [formValue,kernel_quadratic,integral_add' ((hi.smul (1-t)).add
    (hk.smul t)) (hj.smul (t^2-t)),integral_add' (hi.smul (1-t)) (hk.smul t)]
  simp only [Pi.smul_apply,integral_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,formValue]

variable {u v : Pair3 → ℂ}

theorem odd_quadratic (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) (hv : BaseCharge c v)
    (t : ℝ) : oddInternal c (u+t • v) = (1-t)*oddInternal c u +
      t*oddInternal c (u+v)+(t^2-t)*oddInternal c v := by
  have hi := (odd_internal_bound hc hc' hu).1
  have hj := (odd_internal_bound hc hc' hv).1
  have hk := (odd_internal_bound hc hc' (base_add hu hv)).1
  have he : oddLine c (u+t • v) =ᵐ[volume]
      (1-t) • oddLine c u + t • oddLine c (u+v)+(t^2-t) • oddLine c v := by
    filter_upwards [spectator_good hc hc' hu,spectator_good hc hc' hv,
      spectator_good hc hc' (base_add hu hv)] with k h₁ h₂ h₃
    have hh := light_offset_nonneg hc k
    exact form_quadratic (odd_absolute hc hc' hh h₁.2.1) (odd_absolute hc hc' hh h₂.2.1)
      (odd_absolute hc hc' hh h₃.2.1) t
  rw [oddInternal,integral_congr_ae he,integral_add' ((hi.smul (1-t)).add
    (hk.smul t)) (hj.smul (t^2-t)),integral_add' (hi.smul (1-t)) (hk.smul t)]
  simp only [Pi.smul_apply,integral_const_mul,smul_eq_mul,oddInternal]

theorem adverse_quadratic (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) (hv : BaseCharge c v)
    (t : ℝ) : adverseSingle c (u+t • v) = (1-t)*adverseSingle c u +
      t*adverseSingle c (u+v)+(t^2-t)*adverseSingle c v := by
  have hh := odd_quadratic (sub_pos.mpr hc') (sub_lt_self _ hc) (base_flip hu) (base_flip hv) t
  unfold adverseSingle
  rw [show (u+t • v) ∘ Prod.swap = u ∘ Prod.swap + t • (v ∘ Prod.swap) from rfl,
    show (u+v) ∘ Prod.swap = u ∘ Prod.swap + v ∘ Prod.swap from rfl,
    hh,odd_quadratic hc hc' hu hv]
  ring

lemma adverse_nonnegative (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u) :
    0 ≤ adverseSingle c u :=
  add_nonneg (odd_internal_bound (sub_pos.mpr hc') (sub_lt_self _ hc) (base_flip hu)).2.1
    (odd_internal_bound hc hc' hu).2.1

theorem light_quadratic_bound (hc : 0 < c) (hc' : c < 1) (hu : BaseCharge c u)
    (hv : BaseCharge c v) :
    oddInternal c (u+v) ≤ 75/52*oddInternal c u + 75/23*oddInternal c v := by
  have hn := (odd_internal_bound hc hc' (base_add hu (base_smul (-52/23) hv))).2.1
  rw [odd_quadratic hc hc' hu hv] at hn
  linarith only [hn]

end
end Stability
