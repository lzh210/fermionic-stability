import Stability.TrioRow
import Stability.TrioWeight

/-! Three particles in the center-of-mass frame. The two like fermions
have mass 1 and the third has mass (1-a)/a. The charge coupling ν is the
coefficient of Correggi et al. (2012), equations (2.7)–(2.15), divided
by 2π². Energies are in the units of those equations. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Stability
noncomputable section
set_option maxHeartbeats 640000

abbrev TrioWave := Pair3 → ℂ

def trioEnergy (a m : ℝ) (p : Pair3) := trimerKinetic a p.1 p.2 + m
def trioJump (u : Vector3) (p : Pair3) := u p.2 - u p.1
def trioSingular (P : LabPoint) (u : Vector3) (p : Pair3) :=
  (1/trioEnergy P.a P.μ p : ℝ) • trioJump u p
def trioRegular (P : LabPoint) (ψ : TrioWave) (u : Vector3) := ψ - trioSingular P u
def trioDensity (P : LabPoint) (ψ : TrioWave) (u : Vector3) (p : Pair3) :=
  trioEnergy P.a P.μ p * ‖trioRegular P ψ u p‖^2
def trioT (a m : ℝ) (u : Vector3) := singleCost (singleD a m) u + physicalValue a m u
def trioForm (P : LabPoint) (ν : ℝ) (ψ : TrioWave) (u : Vector3) :=
  (∫ p, trioDensity P ψ u p) - P.μ * massNorm ψ +
    4*π^2 * (trioT P.a P.μ u + ν*massNorm u)
def TrioFermionic (ψ : TrioWave) : Prop := ∀ p, ψ p.swap = -ψ p
def TrioInitial (u : Vector3) : Prop :=
  Measurable u ∧ Integrable (fun x => √(1+‖x‖^2)*‖u x‖^2)

structure TrioAdmissible (P : LabPoint) (ψ : TrioWave) (u : Vector3) : Prop where
  charge : TrioInitial u
  measurable : Measurable ψ
  finite : Integrable (fun x => ‖ψ x‖^2)
  regular : Integrable (trioDensity P ψ u)

def TrioBound (P : LabPoint) (ν C : ℝ) : Prop :=
  ∀ (ψ : TrioWave) (u : Vector3), TrioFermionic ψ → TrioAdmissible P ψ u →
    C*massNorm ψ ≤ trioForm P ν ψ u

def TrioStable (P : LabPoint) (ν : ℝ) : Prop := ∃ C, TrioBound P ν C

def TrioUnbounded (P : LabPoint) (ν : ℝ) : Prop :=
  ∀ target : ℝ, ∃ (ψ : TrioWave) (u : Vector3), TrioFermionic ψ ∧ TrioAdmissible P ψ u ∧
    massNorm ψ = 1 ∧ trioForm P ν ψ u < target

variable {a m α : ℝ} {u : Momentum → ℂ}

theorem trio_initial_iff : TrioInitial u ↔ SingleDomain u ∧ Integrable (fun x => ‖u x‖^2) := by
  constructor
  · rintro ⟨hm,hi⟩
    refine ⟨⟨hm,hi.mono' ((measurable_norm.mul (hm.norm.pow_const _)).aestronglyMeasurable)
      ?_⟩,hi.mono' (hm.norm.pow_const _).aestronglyMeasurable ?_⟩
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖x‖*‖u x‖^2)]
      exact mul_le_mul_of_nonneg_right
        ((Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)) (sq_nonneg _)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖]))
  rintro ⟨⟨hm,hi⟩,hj⟩
  refine ⟨hm,(hj.add hi).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ √(1+‖x‖^2)*‖u x‖^2)]
  simp only [Pi.add_apply]
  have hh : √(1+‖x‖^2) ≤ 1+‖x‖ := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity,by nlinarith [norm_nonneg x]⟩
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖u x‖)]

lemma trio_D_sq (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (x : Momentum) :
    singleD a m x ^ 2 = (1-a^2)*‖x‖^2+m := by
  have : 0 < 1-a^2 := by nlinarith
  exact Real.sq_sqrt (by positivity)

lemma trio_D_lower (ha : 0 < a) (hb : a < 1) (m : ℝ) (x : Momentum) :
    √m ≤ singleD a m x := by
  have : 0 < 1-a^2 := by nlinarith
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))

lemma trio_D_zero (ha : 0 < a) (hb : a < 1) (x : Momentum) :
    singleD a 0 x = bareD a x := by
  have : 0 < 1-a^2 := by nlinarith
  rw [singleD,add_zero,Real.sqrt_mul this.le,Real.sqrt_sq (norm_nonneg _),bareD]

lemma trio_D_upper (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (x : Momentum) :
    singleD a m x ≤ singleD a 0 x + √m := by
  have h : 0 ≤ singleD a 0 x := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [trio_D_sq ha hb hm,add_sq,trio_D_sq ha hb le_rfl,Real.sq_sqrt hm]
  linarith [mul_nonneg h (Real.sqrt_nonneg m)]

lemma trio_diag_integrable (ha : 0 < a) (hb : a < 1) (hm : 0 ≤ m) (hu : TrioInitial u) :
    Integrable (fun x => singleD a m x*‖u x‖^2) := by
  obtain ⟨hd,hi⟩ := trio_initial_iff.mp hu
  have hh := hu.1
  apply (((bare_cost_radial a).finite hd).add (hi.const_mul (√m))).mono'
  · apply Measurable.aestronglyMeasurable; unfold singleD; fun_prop
  filter_upwards with x
  have hn : 0 ≤ singleD a m x := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (sq_nonneg _))]
  have h := trio_D_upper ha hb hm x
  rw [trio_D_zero ha hb] at h
  simp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by rw [add_mul]; rfl)

lemma trio_pointwise_shift (ha : 0 < a) (hb : a < 1) (hm : 0 < m) {x : Momentum} (hx : x ≠ 0) :
    √m/8 ≤ singleD a m x - trioPrice a (9/4*√m) x := by
  have ht : 0 < 1-a^2 := by nlinarith
  have hp : 0 < bareD a x := by unfold bareD; positivity
  have hs := trio_shift_scalar hp hm
  have he : (bareD a x)^2 = (1-a^2)*‖x‖^2 := by
    rw [bareD,mul_pow,Real.sq_sqrt ht.le]
  rw [he] at hs
  rw [trioPrice,signedPrice,div_self hp.ne',sub_self,mul_zero,add_zero]
  exact hs

theorem trio_charge_lower (h : CriticalRatio α) (ha : 0 < a) (hb : a < 1)
    (hr : a/(1-a) ≤ α) (hm : 0 < m) (hu : TrioInitial u) :
    √m/8 * massNorm u ≤ trioT a m u := by
  obtain ⟨hd,hi⟩ := trio_initial_iff.mp hu
  have hs : 0 < 9/4*√m := by positivity
  have hD := trio_diag_integrable ha hb hm.le hu
  have hp := (trio_price_radial ha hb hs).finite hd
  have hj := integral_mono_ae (hi.const_mul (√m/8)) (hD.sub hp) (by
    filter_upwards [momentum_ne_zero] with x hx
    simp only [Pi.sub_apply,← sub_mul]
    exact mul_le_mul_of_nonneg_right (trio_pointwise_shift ha hb hm hx) (sq_nonneg _))
  rw [integral_const_mul,integral_sub' hD hp] at hj
  unfold massNorm trioT singleCost
  have ht := trio_schur h ha hb hr hs hd hm.le
  unfold singleCost at ht
  linarith only [ht,hj]

end
end Stability

