import Stability.KernelThreshold

/-! The elementary parameter integral for two translated resolvents
in three dimensions. The quotient is extended at coincident centers. -/
open Real Set MeasureTheory Filter
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

def atanQuot (d z : ℝ) := if d = 0 then z else arctan (d*z)/d
def massPoly (m n d t : ℝ) := t*m^2+(1-t)*n^2+t*(1-t)*d^2
def mixMass (m n d t : ℝ) := √(massPoly m n d t)
def massSlope (m n d t : ℝ) := (m^2-n^2+d^2-2*d^2*t)/(2*mixMass m n d t)
def massPrimitive (m n d t : ℝ) := 2 * atanQuot d (t/(mixMass m n d t+n))
def overlap0 (m n d : ℝ) := 2*π^2 * atanQuot d (1/(m+n))

variable {m n d t : ℝ}

lemma atan_quot_derivative (d z : ℝ) :
    HasDerivAt (atanQuot d) (1/(1+(d*z)^2)) z := by
  by_cases h : d = 0
  · unfold atanQuot; simpa [h] using hasDerivAt_id' z
  have he : atanQuot d = fun x => arctan (d*x)/d := by funext x; simp [atanQuot,h]
  rw [he]
  convert ((hasDerivAt_arctan (d*z)).comp z ((hasDerivAt_id' z).const_mul d)).div_const d using 1
  simp
  field_simp

lemma mass_poly_pos (hm : 0 < m) (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) 1) (d : ℝ) :
    0 < massPoly m n d t := by
  have ha := ht.1
  have hb := sub_nonneg.mpr ht.2
  unfold massPoly
  rcases ha.eq_or_lt with h|h
  · simp [← h]
    positivity
  positivity

lemma mix_mass_pos (hm : 0 < m) (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) 1) (d : ℝ) :
    0 < mixMass m n d t := Real.sqrt_pos.mpr (mass_poly_pos hm hn ht d)

lemma mix_mass_sq (hm : 0 < m) (hn : 0 < n) (ht : t ∈ Icc (0:ℝ) 1) (d : ℝ) :
    mixMass m n d t ^ 2 = massPoly m n d t :=
  Real.sq_sqrt (mass_poly_pos hm hn ht d).le

@[fun_prop] lemma mix_mass_continuous (m n d : ℝ) : Continuous (mixMass m n d) := by
  unfold mixMass massPoly; fun_prop

lemma mix_mass_zero (m d : ℝ) (hn : 0 < n) : mixMass m n d 0 = n := by
  simp [mixMass,massPoly,Real.sqrt_sq hn.le]

lemma mix_mass_one (n d : ℝ) (hm : 0 < m) : mixMass m n d 1 = m := by
  simp [mixMass,massPoly,Real.sqrt_sq hm.le]

lemma mix_mass_derivative (hm : 0 < m) (hn : 0 < n) (d : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (mixMass m n d) (massSlope m n d t) t := by
  have h := hasDerivAt_id' t
  have he : HasDerivAt (massPoly m n d) (m^2-n^2+d^2-2*d^2*t) t := by
    unfold massPoly
    convert ((h.mul_const (m^2)).add ((h.const_sub 1).mul_const (n^2))).add
      ((h.mul (h.const_sub 1)).mul_const (d^2)) using 1
    ring
  exact he.sqrt (mass_poly_pos hm hn ht d).ne'

lemma mass_primitive_derivative (hm : 0 < m) (hn : 0 < n) (d : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (massPrimitive m n d) (1/mixMass m n d t) t := by
  have hM := mix_mass_pos hm hn ht d
  have hh := ((hasDerivAt_id' t).div ((mix_mass_derivative hm hn d ht).add_const n)
    (show mixMass m n d t+n ≠ 0 by positivity))
  have hd := ((atan_quot_derivative d (t/(mixMass m n d t+n))).comp t hh).const_mul 2
  unfold massPrimitive
  convert hd using 1
  simp only [one_mul,massSlope]
  have hs := mix_mass_sq hm hn ht d
  unfold massPoly at hs
  field_simp
  linarith only [hs]

lemma mass_inverse_continuous (hm : 0 < m) (hn : 0 < n) (d : ℝ) :
    ContinuousOn (fun t => 1/mixMass m n d t) (Icc 0 1) :=
  continuousOn_const.div (mix_mass_continuous m n d).continuousOn
    fun _ ht => (mix_mass_pos hm hn ht d).ne'

theorem mass_inverse_integral (hm : 0 < m) (hn : 0 < n) (d : ℝ) :
    (∫ t in (0:ℝ)..1, 1/mixMass m n d t) = 2*atanQuot d (1/(m+n)) := by
  have hh := mass_inverse_continuous hm hn d
  have he : uIcc (0:ℝ) 1 = Icc (0:ℝ) 1 := uIcc_of_le zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => mass_primitive_derivative hm hn d (he ▸ ht))
    (by rw [← he] at hh; exact hh.intervalIntegrable)]
  simp [massPrimitive,mix_mass_one n d hm,atanQuot]

end
end Stability
