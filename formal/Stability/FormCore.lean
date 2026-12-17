import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! A shifted positive quadratic form on a dense complex subspace.
Only the diagonal is given. Its polynomial law on real lines gives
the triangle inequality, and the parallelogram law supplies the
Hermitian inner product via the Jordan–von Neumann theorem. -/
open Real Set Filter
open scoped Topology
namespace Stability
noncomputable section
set_option maxHeartbeats 650000

def EnergyCauchy {E : Type*} [Sub E] (Q : E → ℝ) (w : ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, Q (w n-w m) < ε

structure FormCore (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  domain : Submodule ℂ H
  value : H → ℝ
  dense : Dense (domain : Set H)
  lower : ∀ {x}, x ∈ domain → ‖x‖^2 ≤ value x
  scale : ∀ {x}, x ∈ domain → ∀ a : ℂ, value (a • x) = ‖a‖^2*value x
  line : ∀ {x y}, x ∈ domain → y ∈ domain → ∀ t : ℝ,
    value (x+(t:ℂ) • y) = (1-t)*value x + t*value (x+y) + (t^2-t)*value y
  closable : ∀ u : ℕ → H, (∀ n, u n ∈ domain) → Tendsto u atTop (𝓝 0) →
    EnergyCauchy value u → Tendsto (fun n => value (u n)) atTop (𝓝 0)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (q : FormCore H)

lemma core_nonneg {x : H} (hx : x ∈ q.domain) : 0 ≤ q.value x :=
  (sq_nonneg _).trans (q.lower hx)

lemma core_zero : q.value 0 = 0 := by
  simpa using q.scale q.domain.zero_mem 0

lemma core_triangle {x y : H} (hx : x ∈ q.domain) (hy : y ∈ q.domain) :
    √(q.value (x+y)) ≤ √(q.value x)+√(q.value y) := by
  have hd := discrim_le_zero (a:=q.value y)
    (b:=q.value (x+y)-q.value x-q.value y) (c:=q.value x) (fun t => by
      have hh := core_nonneg q (q.domain.add_mem hx (q.domain.smul_mem (t:ℂ) hy))
      rw [q.line hx hy] at hh
      linarith only [hh])
  rw [discrim] at hd
  have he : q.value (x+y)-q.value x-q.value y ≤ 2*√(q.value x)*√(q.value y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (core_nonneg q hx),Real.sq_sqrt (core_nonneg q hy)]
    linarith only [hd]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt (core_nonneg q hx),Real.sq_sqrt (core_nonneg q hy)]
  linarith only [he]

lemma core_parallelogram {x y : H} (hx : x ∈ q.domain) (hy : y ∈ q.domain) :
    q.value (x+y) + q.value (x-y) = 2*(q.value x+q.value y) := by
  have h := q.line hx hy (-1)
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,← sub_eq_add_neg] at h
  linarith

/-- A separate type prevents any ambiguity between the original norm
and the shifted form norm on the same vectors. -/
def EnergySpace := ↥q.domain

instance energyAddComm : AddCommGroup (EnergySpace q) :=
  inferInstanceAs (AddCommGroup ↥q.domain)
instance energyModule : Module ℂ (EnergySpace q) :=
  inferInstanceAs (Module ℂ ↥q.domain)

def coreInclusion : EnergySpace q →ₗ[ℂ] H := q.domain.subtype

lemma core_inclusion_mem (x : EnergySpace q) : coreInclusion q x ∈ q.domain :=
  (x : ↥q.domain).property

lemma core_inclusion_inj : Function.Injective (coreInclusion q) := q.domain.injective_subtype

instance energyNorm : Norm (EnergySpace q) := ⟨fun x => √(q.value (coreInclusion q x))⟩

lemma energy_norm_def (x : EnergySpace q) : ‖x‖ = √(q.value (coreInclusion q x)) := rfl

lemma energy_norm_sq (x : EnergySpace q) : ‖x‖^2 = q.value (coreInclusion q x) :=
  Real.sq_sqrt (core_nonneg q (core_inclusion_mem q x))

lemma energy_norm_core : NormedSpace.Core ℂ (EnergySpace q) where
  norm_nonneg x := Real.sqrt_nonneg _
  norm_smul c x := by
    rw [energy_norm_def,energy_norm_def,map_smul,q.scale (core_inclusion_mem q x),
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  norm_triangle x y := by
    rw [energy_norm_def,energy_norm_def,energy_norm_def,map_add]
    exact core_triangle q (core_inclusion_mem q _) (core_inclusion_mem q _)
  norm_eq_zero_iff x := by
    constructor
    · intro h
      have ht := q.lower (core_inclusion_mem q x)
      rw [← energy_norm_sq,h] at ht
      apply core_inclusion_inj q
      rw [map_zero,← norm_eq_zero]
      nlinarith
    rintro rfl
    rw [energy_norm_def,map_zero,core_zero,Real.sqrt_zero]

instance energyNormed : NormedAddCommGroup (EnergySpace q) :=
  NormedAddCommGroup.ofCore (energy_norm_core q)
instance energyNormedSpace : NormedSpace ℂ (EnergySpace q) :=
  NormedSpace.ofCore (energy_norm_core q)

instance energyInner : InnerProductSpace ℂ (EnergySpace q) :=
  InnerProductSpace.ofNorm ℂ fun x y => by
    simp only [← sq,energy_norm_sq,map_add,map_sub]
    exact core_parallelogram q (core_inclusion_mem q x) (core_inclusion_mem q y)

end
end Stability
