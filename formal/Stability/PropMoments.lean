import Stability.DirectionalMoment

/-! The three exact spatial moments for products of odd propagators.
Only convergent expressions are integrated. -/
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
namespace Stability
noncomputable section
set_option maxHeartbeats 720000

def HasMoment {X : Type*} [MeasureSpace X] (f : X → ℝ) (a : ℝ) :=
  Integrable f ∧ (∫ x, f x) = a

section
variable {X : Type*} [MeasureSpace X] {f g : X → ℝ} {a b : ℝ}

lemma moment_add (h : HasMoment f a) (k : HasMoment g b) :
    HasMoment (fun x => f x+g x) (a+b) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩

lemma moment_sub (h : HasMoment f a) (k : HasMoment g b) :
    HasMoment (fun x => f x-g x) (a-b) :=
  ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩

lemma moment_scale (t : ℝ) (h : HasMoment f a) : HasMoment (fun x => t*f x) (t*a) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

lemma moment_congr (h : HasMoment f a) (he : ∀ x, g x=f x) (ha : b=a) :
    HasMoment g b := by rwa [funext he,ha]

lemma moment_congr_ae (h : HasMoment f a) (he : g =ᵐ[volume] f) (ha : b=a) :
    HasMoment g b := ⟨h.1.congr he.symm,(integral_congr_ae he).trans (h.2.trans ha.symm)⟩

end

def signed0 (p q : Momentum) (m n : ℝ) :=
  2*(overlap0 m n ‖p-q‖-overlap0 m n ‖p-(-q)‖)
def signed2 (p q : Momentum) (m n : ℝ) :=
  2*(overlap2 p q m n-overlap2 p (-q) m n)
def signedNeg (h p q : Momentum) (m n : ℝ) :=
  (overlapNeg (p+h) (q+h) m n-overlapNeg (p+h) (-q+h) m n)-
  (overlapNeg (-p+h) (q+h) m n-overlapNeg (-p+h) (-q+h) m n)

variable {m n : ℝ}

theorem prop_moment_zero (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    HasMoment (fun x => propDiff p m x * propDiff q n x) (signed0 p q m n) := by
  have h (p q : Momentum) : HasMoment (propProd p q m n) (overlap0 m n ‖p-q‖) :=
    prop_overlap_zero p q hm hn
  apply moment_congr (moment_sub (moment_sub (h p q) (h p (-q)))
    (moment_sub (h (-p) q) (h (-p) (-q))))
  · intro x; simp only [propDiff,propProd]; ring
  rw [signed0,neg_sub_neg,norm_sub_rev q p,
    show -p-q = -(p-(-q)) by module,norm_neg]
  ring

theorem prop_moment_neg (h p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    HasMoment (fun x => invSquare (x+h)*(propDiff p m x * propDiff q n x))
      (signedNeg h p q m n) := by
  have hh (p q : Momentum) :
      HasMoment (fun x => invSquare (x+h)*propProd p q m n x)
        (overlapNeg (p+h) (q+h) m n) := translated_inverse_overlap h p q hm hn
  apply moment_congr (moment_sub (moment_sub (hh p q) (hh p (-q)))
    (moment_sub (hh (-p) q) (hh (-p) (-q)))) _ rfl
  intro x; simp only [propDiff,propProd]; ring

lemma prop_moment_two_identity (p q x : Momentum) (hm : 0 < m) (n : ℝ) :
    ‖x‖^2 * (propDiff p m x * propDiff q n x) =
      4*(⟪p,x⟫ * propOdd p q m n x-⟪p,x⟫ * propOdd p (-q) m n x) -
      invScale p m * (propDiff p m x * propDiff q n x) := by
  rw [← mul_assoc,prop_diff_radius p x hm]
  simp only [propDiff,propOdd,propProd,neg_neg]
  ring

theorem prop_moment_two (p q : Momentum) (hm : 0 < m) (hn : 0 < n) :
    HasMoment (fun x => ‖x‖^2 * (propDiff p m x * propDiff q n x)) (signed2 p q m n) := by
  have hi (q : Momentum) : HasMoment (fun x => ⟪p,x⟫*propOdd p q m n x)
      (∫ x, ⟪p,x⟫*propOdd p q m n x) := ⟨odd_direction_integrable p p q hm hn,rfl⟩
  apply moment_congr (moment_sub (moment_scale 4 (moment_sub (hi q) (hi (-q))))
    (moment_scale (invScale p m) (prop_moment_zero p q hm hn)))
    (fun x => prop_moment_two_identity p q x hm n)
  rw [signed0,signed2]
  linarith only [directional_identity p q hm hn,directional_identity p (-q) hm hn]

end
end Stability
